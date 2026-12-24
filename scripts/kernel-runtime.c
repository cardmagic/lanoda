#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
#endif

#define KERNEL_STACK ((size_t)8 << 30)

static const uint8_t *input_data;
static size_t input_size, input_at;
static const char *input_path;
static _Atomic int64_t *job_counter;
static pid_t root_process;

static void print_name(FILE *stream, int64_t name);
static int64_t kernel_main(void);

static void leave(int status) {
  fflush(stdout);
  fflush(stderr);
  _exit(status);
}
static void fail_host(const char *reason) {
  fflush(stdout);
  fprintf(stderr, "lanoda: host failure: %s (%s)\n", reason, strerror(errno));
  leave(2);
}
__attribute__((noinline, noreturn, cold)) static void array_fault(const char *name, int64_t index) {
  fflush(stdout);
  fprintf(stderr, "lanoda: array index %" PRId64 " is out of bounds for %s\n", index, name);
  leave(2);
  __builtin_unreachable();
}
__attribute__((noinline, noreturn, cold)) static void value_fault(const char *name, int64_t value) {
  fflush(stdout);
  fprintf(stderr, "lanoda: value %" PRId64 " does not fit in %s\n", value, name);
  leave(2);
  __builtin_unreachable();
}
__attribute__((noinline, noreturn, cold)) static void number_fault(void) {
  fflush(stdout);
  fputs("lanoda: division by zero or shift out of range\n", stderr);
  leave(2);
  __builtin_unreachable();
}
static inline int64_t divide(int64_t a, int64_t b) {
  if (__builtin_expect(b == 0 || b == -1, 0)) { if (b == 0) number_fault(); return -a; }
  return a / b;
}
static inline int64_t remain(int64_t a, int64_t b) {
  if (__builtin_expect(b == 0 || b == -1, 0)) { if (b == 0) number_fault(); return 0; }
  return a % b;
}
static inline int64_t shift_left(int64_t a, int64_t b) {
  if (__builtin_expect((uint64_t)b > 63, 0)) number_fault();
  return (int64_t)((uint64_t)a << b);
}
static inline int64_t shift_right(int64_t a, int64_t b) {
  if (__builtin_expect((uint64_t)b > 63, 0)) number_fault();
  return a >> b;
}
static void *make_array(size_t bytes, int shared) {
  void *data = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_ANON | MAP_NORESERVE | (shared ? MAP_SHARED : MAP_PRIVATE), -1, 0);
  if (data == MAP_FAILED) fail_host("cannot reserve an array");
  return data;
}
static void clear_array(void *data, size_t bytes, int shared) {
  if (shared) { memset(data, 0, bytes); return; }
  if (mmap(data, bytes, PROT_READ | PROT_WRITE, MAP_ANON | MAP_NORESERVE | MAP_PRIVATE | MAP_FIXED, -1, 0) != data) fail_host("cannot clear an array");
}
static int64_t host_put_byte(int64_t byte) { putchar((int)(byte & 255)); return 0; }
static int64_t host_next_job(void);
static void begin_jobs(void);
static void report_state(int signal_number);
#ifndef __APPLE__
static const uint32_t digest_constants[64] = {
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

static uint32_t rotate_right(uint32_t value, int count) {
  return (value >> count) | (value << (32 - count));
}

static void digest_block(uint32_t state[8], const unsigned char *block) {
  uint32_t schedule[64], work[8];
  for (int i = 0; i < 16; i++) {
    schedule[i] = (uint32_t)block[4 * i] << 24 | (uint32_t)block[4 * i + 1] << 16 | (uint32_t)block[4 * i + 2] << 8 | block[4 * i + 3];
  }
  for (int i = 16; i < 64; i++) {
    uint32_t early = schedule[i - 15], late = schedule[i - 2];
    schedule[i] = schedule[i - 16] + schedule[i - 7]
      + (rotate_right(early, 7) ^ rotate_right(early, 18) ^ (early >> 3))
      + (rotate_right(late, 17) ^ rotate_right(late, 19) ^ (late >> 10));
  }
  memcpy(work, state, sizeof work);
  for (int i = 0; i < 64; i++) {
    uint32_t first = work[7] + (rotate_right(work[4], 6) ^ rotate_right(work[4], 11) ^ rotate_right(work[4], 25))
      + ((work[4] & work[5]) ^ (~work[4] & work[6])) + digest_constants[i] + schedule[i];
    uint32_t second = (rotate_right(work[0], 2) ^ rotate_right(work[0], 13) ^ rotate_right(work[0], 22))
      + ((work[0] & work[1]) ^ (work[0] & work[2]) ^ (work[1] & work[2]));
    memmove(work + 1, work, 7 * sizeof work[0]);
    work[4] += first;
    work[0] = first + second;
  }
  for (int i = 0; i < 8; i++) state[i] += work[i];
}
#endif

static void digest_input(unsigned char digest[32]) {
#ifdef __APPLE__
  CC_SHA256_CTX state;
  CC_SHA256_Init(&state);
  for (size_t at = 0; at < input_size;) {
    size_t part = input_size - at < ((size_t)1 << 28) ? input_size - at : ((size_t)1 << 28);
    CC_SHA256_Update(&state, input_data + at, (CC_LONG)part);
    at += part;
  }
  CC_SHA256_Final(digest, &state);
#else
  uint32_t state[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
  unsigned char tail[128] = {0};
  size_t whole = input_size / 64 * 64, rest = input_size - whole, length = rest < 56 ? 64 : 128;
  for (size_t at = 0; at < whole; at += 64) digest_block(state, (const unsigned char *)input_data + at);
  memcpy(tail, input_data + whole, rest);
  tail[rest] = 0x80;
  for (int i = 0; i < 8; i++) tail[length - 1 - i] = (unsigned char)((uint64_t)input_size * 8 >> (8 * i));
  for (size_t at = 0; at < length; at += 64) digest_block(state, tail + at);
  for (int i = 0; i < 32; i++) digest[i] = (unsigned char)(state[i / 4] >> (24 - 8 * (i % 4)));
#endif
}

static int64_t host_input_digest(void) {
  unsigned char digest[32];
  digest_input(digest);
  printf("Input: %zu bytes, sha256 ", input_size);
  for (int i = 0; i < 32; i++) printf("%02x", digest[i]);
  putchar('\n');
  fflush(stdout);
  return 0;
}

/* Workers are forks of the loaded, read-only image. A worker that stops for
   any reason is replaced only while jobs remain, and its failure is kept. */
static int worker_fault;
static int64_t host_run_workers(int64_t count, int64_t (*work)(void)) {
  int64_t failures = 0, live = 0;
  fflush(stdout);
  fflush(stderr);
  extern int64_t jobs_remaining(void);
  begin_jobs();
  while (live > 0 || jobs_remaining()) {
    while (live < count && jobs_remaining()) {
      pid_t child = fork();
      if (child < 0) fail_host("cannot start a worker");
      if (child == 0) { if (setvbuf(stdout, NULL, _IOLBF, 0)) errno = 0; leave(work() == 0 ? 0 : 1); }
      live++;
    }
    int status = 0;
    if (live == 0) break;
    pid_t done = wait(&status);
    if (done < 0) { if (errno == EINTR) continue; fail_host("cannot wait for a worker"); }
    live--;
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
      failures++;
      if (WIFSIGNALED(status) || WEXITSTATUS(status) != 1) worker_fault = 1;
      if (WIFSIGNALED(status)) fprintf(stderr, "lanoda: a worker stopped with signal %d\n", WTERMSIG(status));
      fflush(stderr);
    }
  }
  return failures == 0 ? 0 : 1;
}

static const char *second_path;
static void open_input(const char *path) {
  int file = open(path, O_RDONLY);
  struct stat info;
  input_path = path;
  if (file < 0 || fstat(file, &info) != 0 || !S_ISREG(info.st_mode) || info.st_size == 0) { fprintf(stderr, "lanoda: cannot read %s\n", path); leave(1); }
  if (input_data) munmap((void *)input_data, input_size);
  input_size = (size_t)info.st_size;
  input_at = 0;
  input_data = mmap(NULL, input_size, PROT_READ, MAP_PRIVATE, file, 0);
  if (input_data == MAP_FAILED) fail_host("cannot map the input");
  close(file);
}
static int64_t host_next_input(void) {
  if (!second_path) return 1;
  open_input(second_path);
  second_path = NULL;
  return 0;
}
static void *enter_kernel(void *unused) {
  (void)unused;
  int64_t verdict = kernel_main();
  leave(worker_fault ? 2 : verdict == 0 ? 0 : 1);
  return NULL;
}
static void set_option(const char *name, int64_t value);
static void make_arrays(void);

int main(int argc, char **argv) {
  extern const char *const kernel_source_digest;
  int at = 1;
  for (; at + 1 < argc && strncmp(argv[at], "--", 2) == 0; at += 2) {
    char *end = NULL;
    errno = 0;
    int64_t value = strtoll(argv[at + 1], &end, 10);
    if (errno || *end || end == argv[at + 1] || value < 0) { fputs("lanoda: invalid option value\n", stderr); return 2; }
    set_option(argv[at] + 2, value);
  }
  if (argc == 2 && strcmp(argv[1], "--source-digest") == 0) { puts(kernel_source_digest); return 0; }
  if (at + 1 != argc && at + 2 != argc) { fputs("Usage: lanoda-kernel [--workers N] [--fuel N] [--first N] [--last N] [--trace N] FILE [CHALLENGE]\n", stderr); return 2; }
  second_path = at + 2 == argc ? argv[at + 1] : NULL;
  open_input(argv[at]);
  job_counter = mmap(NULL, 16384, PROT_READ | PROT_WRITE, MAP_ANON | MAP_SHARED, -1, 0);
  if (job_counter == MAP_FAILED) fail_host("cannot map the job counter");
  root_process = getpid();
  make_arrays();
  setvbuf(stderr, NULL, _IOFBF, 16384);
  signal(SIGUSR1, report_state);
  pthread_attr_t attributes;
  pthread_t thread = 0;
  if (pthread_attr_init(&attributes) || pthread_attr_setstacksize(&attributes, KERNEL_STACK) || pthread_create(&thread, &attributes, enter_kernel, NULL)) fail_host("cannot start the kernel thread");
  pthread_join(thread, NULL);
  return 2;
}
