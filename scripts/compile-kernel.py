#!/usr/bin/env python3
"""Compile the restricted numeric Lucash kernel to one C translation unit.

The input files stay ordinary strongly typed Lucash, so the interpreter runs
the same source. The accepted subset is small on purpose. Each construct that
is not in the subset stops the compilation.
"""
import argparse
import hashlib
import pathlib
import re
import subprocess
import sys

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z0-9_]*)|(<<=|>>=|\+\+|--|<=|>=|==|!=|&&|\|\||<<|>>|[-+*/%&|^]=|[-+*/%&|^~!<>=?:,()\[\]]))")
BINARY = [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", "<=", ">", ">="], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]
ASSIGN = {"=", "+=", "-=", "*=", "|=", "&=", "^="}
HOST = {"next_line": 0, "input_digest": 0, "next_job": 0, "next_input": 0}
HOST_TEXT = {"expect_text", "at_text", "reject"}
WIDTHS = {"u8": ("uint8_t", 0, 255), "u16": ("uint16_t", 0, 65535), "u32": ("uint32_t", 0, 4294967295), "i64": ("int64_t", None, None)}


class Unsupported(Exception):
    pass


class Expression:
    def __init__(self, text, scope):
        self.scope = scope
        self.tokens = []
        position = 0
        text = text.rstrip()
        while position < len(text):
            match = TOKEN.match(text, position)
            if not match:
                raise Unsupported(f"arithmetic text {text[position:]!r}")
            self.tokens.append(match.group(1) or match.group(2) or match.group(3))
            position = match.end()
        self.at = 0

    def peek(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def take(self, wanted=None):
        token = self.peek()
        if token is None or (wanted is not None and token != wanted):
            raise Unsupported(f"expected {wanted!r}, got {token!r} in {' '.join(self.tokens)}")
        self.at += 1
        return token

    def pure(self):
        value = self.ternary()
        if self.peek() is not None:
            raise Unsupported(f"unexpected {self.peek()!r} in {' '.join(self.tokens)}")
        return value

    def statements(self):
        output = [self.effect()]
        while self.peek() == ",":
            self.take()
            output.append(self.effect())
        if self.peek() is not None:
            raise Unsupported(f"unexpected {self.peek()!r} in {' '.join(self.tokens)}")
        return output

    def effect(self):
        name = self.take()
        if name in ("++", "--"):
            target = self.take()
            return self.store(target, None, "+=" if name == "++" else "-=", "1")
        if not IDENT.fullmatch(name):
            raise Unsupported("an arithmetic statement must assign")
        index = None
        if self.peek() == "[":
            self.take()
            index = self.ternary()
            self.take("]")
        operator = self.take()
        if operator in ("++", "--"):
            return self.store(name, index, "+=" if operator == "++" else "-=", "1")
        if operator not in ASSIGN:
            raise Unsupported(f"an arithmetic statement must assign, got {operator!r}")
        return self.store(name, index, operator, self.ternary())

    def store(self, name, index, operator, value):
        if index is None:
            self.scope.need_scalar(name, True)
            return f"v_{name} {operator} {value};"
        self.scope.need_array(name)
        if operator == "=":
            return f"st_{name}({index}, {value});"
        return f"{{ int64_t at_ = {index}; st_{name}(at_, ld_{name}(at_) {operator[0]} ({value})); }}"

    def ternary(self):
        condition = self.binary(0)
        if self.peek() != "?":
            return condition
        self.take()
        yes = self.ternary()
        self.take(":")
        return f"({condition} ? {yes} : {self.ternary()})"

    def binary(self, level):
        if level == len(BINARY):
            return self.unary()
        left = self.binary(level + 1)
        while self.peek() in BINARY[level]:
            operator = self.take()
            right = self.binary(level + 1)
            if operator in ("/", "%"):
                left = f"{'divide' if operator == '/' else 'remain'}({left}, {right})"
            elif operator in ("<<", ">>"):
                left = f"{'shift_left' if operator == '<<' else 'shift_right'}({left}, {right})"
            elif operator in ("+", "-", "*", "&", "|", "^"):
                left = f"({left} {operator} {right})"
            else:
                left = f"((int64_t)({left} {operator} {right}))"
        return left

    def unary(self):
        token = self.take()
        if token in ("-", "~"):
            return f"({token}{self.unary()})"
        if token == "!":
            return f"((int64_t)!{self.unary()})"
        if token == "(":
            value = self.ternary()
            self.take(")")
            return f"({value})"
        if token.isdigit():
            if len(token) > 1 and token[0] == "0":
                raise Unsupported("octal literal")
            if int(token) >= 1 << 63:
                raise Unsupported("literal exceeds 63 bits")
            return f"INT64_C({token})"
        if not IDENT.fullmatch(token):
            raise Unsupported(f"unexpected {token!r} in {' '.join(self.tokens)}")
        if self.peek() == "[":
            self.scope.need_array(token)
            self.take()
            index = self.ternary()
            self.take("]")
            return f"ld_{token}({index})"
        self.scope.need_scalar(token, False)
        if token in self.scope.unit.constants:
            return f"(INT64_C({self.scope.unit.constants[token]}))"
        return f"v_{token}"


def split_commands(text):
    """Split one line at semicolons outside quotes and parentheses."""
    parts, depth, quote, start, position = [], 0, None, 0, 0
    while position < len(text):
        char = text[position]
        if quote:
            if char == "\\" and quote == '"':
                position += 1
            elif char == quote:
                quote = None
        elif char in "\"'":
            quote = char
        elif char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
        elif char == ";" and depth == 0:
            parts.append(text[start:position])
            start = position + 1
        position += 1
    if quote or depth:
        raise Unsupported("unbalanced quotes or parentheses")
    parts.append(text[start:])
    return [part.strip() for part in parts if part.strip()]


def split_chain(text):
    """Split `a && b` or `a || b` outside quotes and parentheses."""
    depth, quote, found = 0, None, []
    for position, char in enumerate(text):
        if quote:
            quote = None if char == quote else quote
        elif char in "\"'":
            quote = char
        elif char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
        elif depth == 0 and text[position:position + 2] in ("&&", "||") and (not found or found[-1][0] != position - 1):
            found.append((position, text[position:position + 2]))
    if not found:
        return None
    if len(found) != 1:
        raise Unsupported("more than one && or || in a command list")
    position, operator = found[0]
    return text[:position].strip(), operator, text[position + 2:].strip()


def split_words(text):
    words, current, quote, depth = [], "", None, 0
    for char in text:
        if quote:
            current += char
            if char == quote:
                quote = None
            continue
        if char in "\"'":
            quote = char
        elif char.isspace():
            if current:
                words.append(current)
            current = ""
            continue
        current += char
    if quote or depth:
        raise Unsupported("unbalanced word")
    if current:
        words.append(current)
    return words


class Unit:
    def __init__(self, storage):
        self.constants, self.scalars, self.arrays, self.functions = {}, {}, {}, {}
        self.storage = storage
        self.bodies = []
        self.called = set()


class Scope:
    def __init__(self, unit, parameters):
        self.unit = unit
        self.locals = set(parameters)

    def need_scalar(self, name, write):
        if name in self.locals or name in self.unit.scalars:
            return
        if not write and name in self.unit.constants:
            return
        raise Unsupported(f"undeclared scalar {name}")

    def need_array(self, name):
        if name not in self.unit.arrays:
            raise Unsupported(f"undeclared array {name}")


class Body:
    def __init__(self, unit, scope, commands):
        self.unit, self.scope, self.commands, self.at = unit, scope, commands, 0

    def argument(self, word):
        if len(word) >= 2 and word[0] == '"' and word[-1] == '"':
            word = word[1:-1]
        if re.fullmatch(r"-?\d+", word):
            return Expression(word, self.scope).pure()
        match = re.fullmatch(r"\$([A-Za-z_]\w*)", word) or re.fullmatch(r"\$\(\((.*)\)\)", word)
        if not match:
            raise Unsupported(f"argument {word!r}")
        return Expression(match.group(1), self.scope).pure()

    def call(self, text):
        words = split_words(text)
        name, arguments = words[0], words[1:]
        if name in HOST_TEXT:
            if len(arguments) != 1 or not re.fullmatch(r"\"[^\"]*\"|'[^']*'", arguments[0]):
                raise Unsupported(f"{name} takes one quoted text")
            quote, literal = arguments[0][0], arguments[0][1:-1]
            if quote == '"' and re.search(r"[$`\\]", literal):
                raise Unsupported(f"{name} takes fixed text")
            data = literal.encode()
            escaped = "".join(f"\\{byte:03o}" for byte in data)
            return f'host_{name}("{escaped}", {len(data)})'
        if name in HOST:
            if arguments:
                raise Unsupported(f"{name} takes no arguments")
            return f"host_{name}()"
        if name == "put_byte":
            if len(arguments) != 1:
                raise Unsupported("put_byte takes one argument")
            return f"host_put_byte({self.argument(arguments[0])})"
        if name == "run_workers":
            if len(arguments) != 2 or not IDENT.fullmatch(arguments[1]):
                raise Unsupported("run_workers takes a count and a function name")
            self.unit.called.add((arguments[1], 0))
            return f"host_run_workers({self.argument(arguments[0])}, f_{arguments[1]})"
        if not IDENT.fullmatch(name):
            raise Unsupported(f"command {text!r}")
        self.unit.called.add((name, len(arguments)))
        return f"f_{name}({', '.join(self.argument(word) for word in arguments)})"

    def condition(self, text):
        chain = split_chain(text)
        if chain:
            return f"({self.condition(chain[0])} {chain[1]} {self.condition(chain[2])})"
        if text.startswith("! "):
            return f"!({self.condition(text[2:].strip())})"
        match = re.fullmatch(r"\(\((.*)\)\)", text)
        if match:
            return f"({Expression(match.group(1), self.scope).pure()} != 0)"
        return f"({self.call(text)} == 0)"

    def echo(self, text):
        if len(text) < 2 or text[0] != '"' or text[-1] != '"':
            raise Unsupported("echo takes one double-quoted text")
        text = text[1:-1]
        output, position = [], 0
        for match in re.finditer(r"\$\(\((.*?)\)\)|\$([A-Za-z_]\w*)", text):
            literal = text[position:match.start()]
            output.append(("text", literal))
            output.append(("number", Expression(match.group(1) or match.group(2), self.scope).pure()))
            position = match.end()
        output.append(("text", text[position:]))
        code = ""
        for kind, value in output:
            if kind == "number":
                code += f'printf("%lld", (long long)({value})); '
            elif value:
                if re.search(r'[$`\\"]', value):
                    raise Unsupported("echo text")
                code += f'fputs("{value}", stdout); '
        return code + "putchar('\\n');"

    def simple(self, text):
        chain = split_chain(text)
        if chain:
            left, operator, right = chain
            test = self.condition(left)
            return f"if ({test if operator == '&&' else '!' + test}) {{ {self.simple(right)} }}"
        if text in ("break", "continue"):
            return text + ";"
        match = re.fullmatch(r"return ([01])", text)
        if match:
            return f"return {match.group(1)};"
        match = re.fullmatch(r"\(\((.*)\)\)", text)
        if match:
            return " ".join(Expression(match.group(1), self.scope).statements())
        match = re.fullmatch(r"local ([A-Za-z_]\w*): number = (.+)", text)
        if match:
            name = match.group(1)
            if name in self.unit.scalars or name in self.unit.arrays or name in self.unit.constants:
                raise Unsupported(f"local {name} hides a global")
            value = self.argument(match.group(2))
            if name in self.scope.locals:
                raise Unsupported(f"repeated local {name}")
            self.scope.locals.add(name)
            self.declared.append(name)
            return f"v_{name} = {value};"
        match = re.fullmatch(r"([A-Za-z_]\w*)=\(\)", text)
        if match:
            self.scope.need_array(match.group(1))
            return f"clear_{match.group(1)}();"
        if text.startswith("echo "):
            return self.echo(text[5:].strip())
        return self.call(text) + ";"

    def block(self, ends, depth):
        output = []
        while True:
            if self.at >= len(self.commands):
                raise Unsupported(f"missing {ends}")
            text = self.commands[self.at]
            word = text.split(None, 1)[0]
            if word in ends:
                return output
            self.at += 1
            pad = "  " * depth
            if word == "if":
                output.append(f"{pad}if ({self.condition(text[3:].strip())}) {{")
                self.keyword("then")
                output += self.block(("elif", "else", "fi"), depth + 1)
                while True:
                    text = self.commands[self.at]
                    word = text.split(None, 1)[0]
                    if word == "elif":
                        self.at += 1
                        output.append(f"{pad}}} else if ({self.condition(text[5:].strip())}) {{")
                        self.keyword("then")
                        output += self.block(("elif", "else", "fi"), depth + 1)
                    elif word == "else":
                        self.keyword("else")
                        output.append(f"{pad}}} else {{")
                        output += self.block(("fi",), depth + 1)
                    else:
                        self.keyword("fi")
                        if self.at and self.commands[self.at - 1] != "fi":
                            raise Unsupported("text after fi")
                        break
                output.append(f"{pad}}}")
            elif word == "while":
                output.append(f"{pad}while ({self.condition(text[6:].strip())}) {{")
                self.loop(output, depth)
            elif word == "for":
                match = re.fullmatch(r"for \(\((.*?);(.*?);(.*?)\)\)", text)
                if not match:
                    raise Unsupported(f"loop {text!r}")
                start = " ".join(Expression(match.group(1), self.scope).statements())
                test = Expression(match.group(2), self.scope).pure()
                step = " ".join(Expression(match.group(3), self.scope).statements())
                output.append(f"{pad}{start} for (; {test}; ({{ {step} }})) {{")
                self.loop(output, depth)
            else:
                output.append(pad + self.simple(text))

    def loop(self, output, depth):
        self.keyword("do")
        output += self.block(("done",), depth + 1)
        self.keyword("done")
        output.append("  " * depth + "}")

    def keyword(self, name):
        text = self.commands[self.at]
        if text == name:
            self.at += 1
        elif text.startswith(name + " ") and name in ("then", "else", "do"):
            self.commands[self.at] = text[len(name):].strip()
        else:
            raise Unsupported(f"expected {name}, got {text!r}")

    def compile(self):
        self.declared = []
        output = self.block(("}",), 1)
        if self.at != len(self.commands) - 1:
            raise Unsupported("text after the function body")
        last = self.commands[self.at - 1]
        if not re.fullmatch(r"return [01]|reject .*", last):
            raise Unsupported("a function must end with return or reject")
        return output + ([] if last.startswith("return") else ["  return 1;"])


def read_module(unit, path):
    lines = path.read_text().splitlines()
    if lines[0] != "# typed: strong":
        raise Unsupported(f"{path}: the first line must be `# typed: strong`")
    number = 0
    while number < len(lines):
        text = lines[number].strip()
        where = f"{path}:{number + 1}"
        number += 1
        try:
            if not text or text.startswith("#") or text.startswith("import "):
                continue
            match = re.fullmatch(r"const ([A-Za-z_]\w*): number = (-?\d+)", text)
            if match:
                if match.group(1) in unit.constants:
                    raise Unsupported(f"repeated constant {match.group(1)}")
                if abs(int(match.group(2))) >= 1 << 63:
                    raise Unsupported(f"wide constant {match.group(1)}")
                unit.constants[match.group(1)] = int(match.group(2))
                continue
            if text.startswith("declare -gi "):
                for word in text[12:].split():
                    name, _, value = word.partition("=")
                    if value and unit.scalars.get(name, 0) not in (0, int(value)):
                        raise Unsupported(f"two initial values for {name}")
                    unit.scalars[name] = int(value or unit.scalars.get(name, 0))
                continue
            if text.startswith("declare -ga "):
                for name in text[12:].split():
                    unit.arrays[name] = unit.storage.get(name, ("i64", 1 << 24, False))
                continue
            match = re.fullmatch(r"(?:export )?function ([A-Za-z_]\w*)\((.*)\): boolean \{", text)
            if not match:
                raise Unsupported(f"top-level text {text!r}")
            name = match.group(1)
            if name in unit.functions:
                raise Unsupported(f"repeated function {name}")
            parameters = []
            for part in filter(None, (item.strip() for item in match.group(2).split(","))):
                parameter = re.fullmatch(r"([A-Za-z_]\w*): number", part)
                if not parameter:
                    raise Unsupported(f"parameter {part!r}")
                parameters.append(parameter.group(1))
            unit.functions[name] = len(parameters)
            commands, first = [], number + 1
            while True:
                if number >= len(lines):
                    raise Unsupported("function without end")
                line = lines[number]
                number += 1
                stripped = line.strip()
                if stripped and not stripped.startswith("#"):
                    commands += split_commands(stripped)
                if line == "}":
                    break
            unit.bodies.append((path, first, name, parameters, commands))
        except Unsupported as error:
            raise SystemExit(f"{where}: {error}")


RUNTIME = (pathlib.Path(__file__).resolve().parent / "kernel-runtime.c")


def emit(unit, source_digest):
    output = [RUNTIME.read_text()]
    output.append(f'const char *const kernel_source_digest = "{source_digest}";')
    for name, value in sorted(unit.scalars.items()):
        output.append(f"static int64_t v_{name} = {value};")
    for name, (width, capacity, shared) in sorted(unit.arrays.items()):
        kind, low, high = WIDTHS[width]
        output.append(f"static {kind} *a_{name}; static int64_t cap_{name} = INT64_C({capacity});")
        output.append(f"static inline int64_t ld_{name}(int64_t i) {{ if (__builtin_expect((uint64_t)i >= (uint64_t)cap_{name}, 0)) array_fault(\"{name}\", i); return (int64_t)a_{name}[i]; }}")
        guard = f"if (__builtin_expect(v < {low} || v > INT64_C({high}), 0)) value_fault(\"{name}\", v); " if low is not None else ""
        output.append(f"static inline void st_{name}(int64_t i, int64_t v) {{ if (__builtin_expect((uint64_t)i >= (uint64_t)cap_{name}, 0)) array_fault(\"{name}\", i); {guard}a_{name}[i] = ({kind})v; }}")
        output.append(f"static void clear_{name}(void) {{ clear_array(a_{name}, sizeof({kind}) * cap_{name}, {int(shared)}); }}")
    output.append("static void make_arrays(void) {")
    for name, (width, capacity, shared) in sorted(unit.arrays.items()):
        if name == "lineBytes":
            output.append("  cap_lineBytes = 0;")
            continue
        output.append(f"  a_{name} = make_array(sizeof({WIDTHS[width][0]}) * cap_{name}, {int(shared)});")
    output.append("}")
    for name, count in sorted(unit.functions.items()):
        output.append(f"static int64_t f_{name}({', '.join(['int64_t'] * count) or 'void'});")
    output.append(HOST_CODE)
    for path, line, name, parameters, commands in unit.bodies:
        scope = Scope(unit, parameters)
        for parameter in parameters:
            if parameter in unit.scalars or parameter in unit.arrays or parameter in unit.constants:
                raise SystemExit(f"{path}: {name}: parameter {parameter} hides a global")
        body = Body(unit, scope, commands)
        try:
            code = body.compile()
        except Unsupported as error:
            place = commands[min(body.at, len(commands)) - 1] if commands else ""
            raise SystemExit(f"{path}:{line}: function {name}, near {place!r}: {error}")
        signature = ", ".join(f"int64_t v_{item}" for item in parameters) or "void"
        output.append(f"static int64_t f_{name}({signature}) {{")
        output += [f"  int64_t v_{item} = 0;" for item in body.declared]
        output += code + ["}"]
    for name, count in unit.called:
        if unit.functions.get(name) != count:
            raise SystemExit(f"call of {name} with {count} arguments, declared {unit.functions.get(name)}")
    output.append("static int64_t kernel_main(void) { return f_main(); }")
    return "\n".join(output) + "\n"


HOST_CODE = r"""
static int64_t host_next_line(void) {
  if (input_at >= input_size) { cap_lineBytes = 0; v_lineLength = 0; return 1; }
  const uint8_t *start = input_data + input_at;
  const uint8_t *stop = memchr(start, '\n', input_size - input_at);
  size_t length = stop ? (size_t)(stop - start) : input_size - input_at;
  a_lineBytes = (uint8_t *)start;
  cap_lineBytes = (int64_t)length;
  v_lineLength = (int64_t)length;
  v_cursor = 0;
  v_lineNumber += 1;
  input_at += length + (stop ? 1 : 0);
  return 0;
}
static int64_t host_next_job(void) {
  int64_t job = atomic_fetch_add(job_counter, 1);
  if (job > v_lastDeclaration) { atomic_store(job_counter, v_lastDeclaration + 1); return 1; }
  v_currentDeclaration = job;
  return 0;
}
int64_t jobs_remaining(void) { return atomic_load(job_counter) <= v_lastDeclaration; }
static void report_state(int signal_number) {
  (void)signal_number;
  dprintf(2, "State %d: declaration %lld fuel %lld nodes %lld\n", (int)getpid(), (long long)v_currentDeclaration, (long long)v_fuel, (long long)(v_nodeCount - v_temporaryBase));
}
static void begin_jobs(void) { atomic_store(job_counter, v_firstDeclaration); }
static void print_name(FILE *stream, int64_t name) {
  if (name <= 0) { fputs("anonymous", stream); return; }
  if (ld_nameParent(name) != 0) { print_name(stream, ld_nameParent(name)); fputc('.', stream); }
  int64_t text = ld_nameText(name);
  if (ld_nameNumeric(name)) { fprintf(stream, "%lld", (long long)text); return; }
  for (int64_t i = 0; i < ld_textLength(text); i++) fputc((int)ld_textBytes(ld_textStart(text) + i), stream);
}
static void set_option(const char *name, int64_t value) {
  if (strcmp(name, "workers") == 0 && value >= 1 && value <= 256) v_workers = value;
  else if (strcmp(name, "fuel") == 0 && value >= 1) v_fuelLimit = value;
  else if (strcmp(name, "first") == 0 && value >= 1) v_firstDeclaration = value;
  else if (strcmp(name, "last") == 0) v_lastDeclaration = value;
  else if (strcmp(name, "trace") == 0) v_trace = value;
  else { fputs("lanoda: unknown or invalid option\n", stderr); leave(2); }
}
static int64_t host_at_text(const char *text, int64_t length) {
  if (v_cursor < 0 || v_cursor + length > cap_lineBytes) return 1;
  if (memcmp(a_lineBytes + v_cursor, text, (size_t)length) != 0) return 1;
  v_cursor += length;
  return 0;
}
static int64_t host_reject(const char *text, int64_t length) {
  fflush(stdout);
  flockfile(stderr);
  fprintf(stderr, "lanoda: %.*s (line %lld, declaration %lld", (int)length, text, (long long)v_lineNumber, (long long)v_currentDeclaration);
  if (v_currentDeclaration > 0) { fputs(", ", stderr); print_name(stderr, ld_declName(v_currentDeclaration)); }
  fputs(")\n", stderr);
  funlockfile(stderr);
  leave(1);
  return 1;
}
static int64_t host_expect_text(const char *text, int64_t length) {
  if (host_at_text(text, length) == 0) return 0;
  return host_reject("export record is not canonical", 30);
}
"""


def read_storage(path):
    storage = {}
    for line in path.read_text().splitlines():
        words = line.split()
        if not words:
            continue
        name, width, bits = words[0], words[1], int(words[2])
        if width not in WIDTHS or name in storage or words[3:] not in ([], ["shared"]):
            raise SystemExit(f"{path}: invalid storage row {line!r}")
        storage[name] = (width, 1 << bits, words[3:] == ["shared"])
    return storage


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", type=pathlib.Path, default=RUNTIME.parent.parent / "kernel")
    parser.add_argument("--output", type=pathlib.Path, required=True)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--debug", action="store_true")
    options = parser.parse_args()
    unit = Unit(read_storage(options.kernel / "storage.txt"))
    digest = hashlib.sha256()
    modules = sorted(path for path in options.kernel.glob("*.lsh") if path.name not in ("host.lsh", "main.lsh"))
    for path in [*modules, options.kernel / "storage.txt", RUNTIME, pathlib.Path(__file__)]:
        digest.update(path.name.encode() + b"\0" + path.read_bytes() + b"\0")
    for path in modules:
        read_module(unit, path)
    repeated = unit.constants.keys() & (unit.scalars.keys() | unit.arrays.keys())
    if repeated:
        raise SystemExit(f"constants with the name of a variable: {sorted(repeated)}")
    code = emit(unit, digest.hexdigest())
    options.output.parent.mkdir(parents=True, exist_ok=True)
    source = options.output.with_suffix(".c")
    source.write_text(code)
    flags = ["-O1", "-g", "-fsanitize=undefined"] if options.debug else ["-O3", "-g", "-mcpu=native" if sys.platform == "darwin" else "-march=native"]
    command = [options.cc, "-std=gnu17", "-fwrapv", "-fno-strict-aliasing", "-Wall", "-Werror=implicit", "-Wno-unused-function", "-Wno-unused-variable", "-Wno-unused-but-set-variable", "-Wno-parentheses-equality", "-Wno-unused-value", *flags, "-o", str(options.output), str(source)]
    subprocess.run(command, check=True)


if __name__ == "__main__":
    main()
