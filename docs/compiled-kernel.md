# Compiled kernel for complete exports

The interpreted checker in `src/` cannot hold or check an export of
93 million expressions. The compiled kernel in `kernel/` can. It is a separate
and complete implementation of the Lean 4 typing rules for safe declarations.

## How it works

The proof rules are strongly typed Lucash source in `kernel/*.lsh`. The source
uses a small numeric subset of the language. The compiler in `compiler/*.lsh`
translates that subset to WebAssembly and refuses all other text. The compiler
is also strongly typed Lucash. `std:wasm` of Lucash then runs the module as
machine code. You need no Python, no C compiler and no Lean.

```sh
bin/lanoda-kernel.lsh --workers 8 --fuel 20000000 SOLUTION.ndjson CHALLENGE.ndjson
```

Use Lucash 0.10.0 or newer, because the kernel needs `std:wasm`. The first start compiles the kernel
in about 10 seconds. The result stays in `~/.cache/lanoda`, or in the folder
that `LANODA_CACHE` names, with a copy of the source. A later start uses it
only if each source file and the Lucash version are the same. You can delete
the cache at any time.

The same source also runs in the Lucash interpreter without the compiler. The
interpreter is useful for small exports only:

```sh
scripts/interpret-kernel.sh fixtures/hidden-index.ndjson
```

| File | Content |
|---|---|
| `kernel/rules.lsh` | Small pure rules with proven contracts |
| `kernel/arena.lsh` | Shared terms, substitution, universe comparison |
| `kernel/natural.lsh` | Natural numbers of any size |
| `kernel/check.lsh` | Type inference, reduction, conversion |
| `kernel/inductive.lsh` | Inductive, mutual and nested families, recursors |
| `kernel/primitive.lsh` | Permitted axioms, quotients, pinned families |
| `kernel/certificate.lsh` | Certificates for native arithmetic |
| `kernel/load.lsh` | Strict parser for canonical NDJSON 3.1.0 |
| `kernel/verify.lsh` | Declaration order, workers, final account |
| `kernel/machine.lsh` | Input lines, output, faults, start of a worker |
| `kernel/digest.lsh` | SHA-256 of the input |
| `kernel/storage.txt` | Width, capacity and class of each table |
| `compiler/*.lsh` | Compiler from the numeric subset to WebAssembly |

## Memory and workers

Each table has a fixed capacity. Each load and each store checks the index, and
each store checks the width of the value. A failed check stops the run with
status 2.

Workers are threads. They share the loaded export, and each worker has its own
caches. The class of a table in `kernel/storage.txt` says who can store to it:

| Class | Rule |
|---|---|
| `frozen` | Only the loader stores. A store by a worker is a fault. |
| `region` | The loader fills the start. Each worker stores only to its own part of the rest. All other stores are faults. |
| `result` | Each worker stores the result of its own declaration. |
| `copied` | Each worker starts with a copy of the loaded table. |
| none | Private to a worker and empty at its start. A store before the workers start is a fault. |
| `scratch` | Private to a worker. The loader also uses its own instance for temporary values. |

More workers thus give a smaller region to each worker. A full region is a
fault, not an acceptance. A worker gets new private memory after 8 million
cached results, so its caches do not grow without a limit. This and the order
of the work can change the fuel that a declaration uses.

## Rules for acceptance

Status 1 is a rejection. Status 2 is a usage error or a stopped or faulty
worker. The program returns status 0 and prints `Verification is COMPLETE` only if
each declaration in the export passes. All other results are failures. This
includes exhausted fuel, a stopped worker, a partial range and a value that is
too large for its array.

- Each theorem, definition and opaque value is checked against its type.
- The three axioms are `propext`, `Classical.choice` and `Quot.sound`. The
  kernel builds each axiom type and compares it exactly. All other axioms fail.
- The kernel derives each recursor type and each recursor rule. It compares
  them with the export. It does not trust the exported rules.
- Each primitive name, for example `Quot.mk` or `Nat.zero`, is reserved for one
  kind of declaration. `String.ofList` and `Char.ofNat` can have any kind, but
  the kernel checks their types. A reserved constructor must belong to the family in its
  name. A primitive family cannot be part of a mutual group.
- A declaration can use only constants from earlier records. The kernel can
  thus check declarations in parallel with the result of a sequential check.
- With a challenge file, each challenge constant must have the same kind,
  universe parameters and type in the solution. Each challenge definition must
  have the same value. Each inductive group must have the same members. The
  challenge must declare each constant that it uses, and it must not repeat a
  declaration. All five target statements must be
  present. `sorryAx` is the only challenge constant that can be absent from
  the solution.

## Proven contracts

`kernel/rules.lsh` contains 19 small pure rules with 22 `ensures` clauses. Z3
proves each clause for all values of the arguments, through `lsc --verify`:

```sh
lsc --level strong --verify kernel/rules.lsh
```

| Rules | What Z3 proves |
|---|---|
| `permitted_axiom`, `names_axiom`, `absent_axiom` | The three permitted axioms, and the only challenge axiom that can be absent |
| `names_family`, `names_constructor`, `names_operation`, `names_quotient`, `names_theorem` | The numbers of the known names that are reserved for each kind of declaration |
| `target_statement`, `full_account` | The five target statements. A full account has at least one declaration, and all declarations passed. |
| `earlier_entry`, `claimed_job` | An index names an earlier record, and a job is in its range |
| `bounded_digits`, `canonical_digits`, `regular_height` | Limits of numbers. A regular height stays between the two special heights. |
| `high_surrogate`, `low_surrogate`, `joined_surrogates`, `unicode_character` | Valid characters. Two surrogates give a code from 65536 to 1114111. |

A rule has no `requires` clause, so its callers have no condition to meet. The
compiler refuses a rule that has one. It also refuses a rule that reads or
changes a table or a variable, or that calls a function.

A proof uses exact numbers. In the compiled kernel, a sum, a difference or a
product in a rule that does not fit in a signed 64-bit number stops the run with status 2. The
compiled rule does not check the `ensures` clauses again. The interpreter
checks them at each call.

These proofs cover the rules only. They do not cover the calls of the rules or
the other functions of the kernel, and they do not show that the kernel is
correct. `tests/kernel-rules.test.lsh` compares the numbers in the rules with
the constants in `kernel/check.lsh`.

## Native arithmetic

Literals use native arithmetic only after the kernel checks a certificate.

| Operation | Certificate |
|---|---|
| `add`, `sub`, `mul`, `pow`, `beq`, `ble` | Recursion equations, by conversion |
| `shiftLeft` | Recursion equations, by conversion |
| `mod` | `Nat.mod_lt`, `Nat.mod_add_div` |
| `div` | The `mod` certificate and `Nat.div_zero` |
| `shiftRight` | Recursion equations, by conversion, and the `div` certificate |
| `gcd` | `Nat.gcd_zero_left`, `Nat.gcd_rec` and the `mod` certificate |

The kernel builds each theorem statement and compares it by conversion. The
name only finds the theorem. These theorems have one solution, so they
determine the native result. The equation certificates follow from conversion.
The theorem certificates give a provable equation, and the kernel uses it as
a conversion rule for closed literals. The official Lean kernel also has this
rule, but without a certificate.

## Verified export

The kernel accepted the complete pinned export on 24 December 2026.

| Input | Bytes | SHA-256 |
|---|---:|---|
| Compact solution | 5,172,274,528 | `ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b` |
| Challenge | 354,827,875 | `20eb99a04b40f6afe1b44931e7ee82b15208542517dc588ace9634acffc41694` |

The runs used `--workers 8 --fuel 20000000` on an Apple M2 Ultra with 64 GB of
RAM. Two complete runs took 135 and 142 seconds and used at most 12.4 GB. The
earlier C translation took 53 to 138 seconds. The output was:

```text
riemannHypothesis: challenge statement is identical (type node 93307692)
riemannZeta_eq_zero_re: challenge statement is identical (type node 6356711)
LFunction_ne_zero_of_half_lt_re: challenge statement is identical (type node 6356710)
LFunction_eq_zero_re: challenge statement is identical (type node 93312356)
LFunction_eq_zero_re_of_isPrimitive: challenge statement is identical (type node 93312378)
Compared 54234 challenge constants, 1 placeholder axiom omitted, 5 target statements identical
propext: permitted axiom assumption
Quot.sound: permitted axiom assumption
Classical.choice: permitted axiom assumption
Checked target theorem riemannHypothesis at declaration 204570
Checked 204583 of 204583 declarations
Checked 165589 theorems, 36489 definitions, 79 opaque values, 2419 inductive groups, 4 quotient constants, 3 axiom assumptions
Verification is COMPLETE
```

The [roadmap](verification-roadmap.md#pinned-target) has the download links.
The result says that the proof terms have the stated types in this kernel. It
is not a review of the mathematics or of the Mathlib definitions.

## Trusted base

A result of the compiled kernel depends on these parts:

- the rules in `kernel/*.lsh` and `kernel/storage.txt`;
- the compiler in `compiler/*.lsh`;
- Lucash, which runs the compiler, and its WebAssembly engine, Wasmtime;
- the operating system and the hardware.

This is more than the trusted base of the interpreted checker. The tests below
decrease the risk, but they are not a proof of correctness. Lean and other
checkers are test references only. They do not decide a verdict.

## Tests

| Command | Subject |
|---|---|
| `lvx lest tests/kernel.test.lsh` | All of the subjects below, with small samples |
| `lvx lest tests/kernel-rules.test.lsh` | Proven contracts and the numbers of the known names |
| `scripts/test-kernel-adversary.py` | Invalid exports, universes and arithmetic against Python models |
| `scripts/test-kernel-mutations.py` | Changed Lean exports against an external checker |
| `scripts/test-kernel-parity.py` | Compiled kernel against the interpreter |
| `scripts/test-compile-kernel.py` | Compiler against the interpreter, refused text, faults |

The test scripts use Python. The kernel does not.

An earlier revision translated the same rules to C. With one worker and without
new worker memory, both programs give identical output for each of the 147
fixtures and for six exports of 351 MB to 1.3 GB. The output includes the fuel
and the expression count of each declaration. The verdict, the messages and
these counts were also identical for 3,000 random changes of the fixtures.

An independent audit found two defects in an earlier local revision. Each one
let an export prove False. `fixtures/unsound-*.ndjson` keeps those exports as
regression tests. The mutation test uses two
reference checkers, because one reference is not sufficient to find them.

A second audit found no proof of False. It found four places where the kernel
was less strict than Lean or accepted a damaged challenge. The kernel now
refuses all four. `fixtures/invalid-*.ndjson` and the challenge cases in
`scripts/test-kernel-adversary.py` test them.

A review with a third model found no invalid export that the kernel accepts as
a proof of False. It found valid Lean exports that the kernel refused, an
incomplete comparison of damaged challenges, and weak tests. The kernel now
agrees with Lean on the exports in `fixtures/KernelFamilies.lean`.

A fourth review, of the WebAssembly version, found no proof of False. It found
that a challenge passed with a constructor in the wrong group or with another
order of the types in a group. The parser also accepted a comma after the last
recursor rule and wrong text at the end of the first line. The kernel now
refuses all four. The compiler also refuses
more text outside its subset, for example a `local` in a branch.

A fifth review, of the complete change, found no proof of False. It found that
a challenge passed if it used a number or a text without the constants for it,
or an unbound variable in a proof. The parser also accepted a definition height
above the limit of Lean. The kernel now refuses all of these.

## Limits

- The kernel refuses unsafe and partial declarations.
- The parser accepts only the canonical key order of `lean4export` 3.1.0.
- A file without a challenge has no end marker. A file that stops after a
  complete record is a smaller valid export. Use the challenge and the input
  digest for a final verdict.
- The kernel unfolds definitions before it looks for nested families. Thus it
  accepts some nested families that Lean refuses, for example a definition
  that hides `List`. No unsound result of this difference is known.
- The kernel joins nested families that are equal by conversion, for example
  `List T` and `List (id T)`. Lean keeps them separate, so the kernel refuses
  such an export.
- If the first record of a primitive name has a JSON escape, for example
  `N\u0061t`, the name is not reserved. The kernel then does not use it as a
  primitive. `lean4export` does not write such an escape.
- The kernel simplifies `imax u 0` to `0` when it reads the export. Thus it does
  not see an undeclared universe parameter in `u`, which Lean refuses. The level
  is 0 for each value of `u`, so the meaning of the declaration is the same.
- The challenge comparison does not compare proofs, reducibility hints or the
  order of the declarations. It is a comparison of statements, and the kernel
  checks the proofs and the order in the solution.
- A text literal with characters is an unknown value of the type `String` if the
  export has no `Char.ofNat`. The kernel refuses to unfold it.
- The limits of the input window and of the worker regions are variables of the
  kernel source. The compiler does not check that they are positive.
- The kernel reads the input two times, first for the digest and then for the
  check. Do not change the file during a run.
- The cache is as trusted as the source. A person who can change the compiled
  module in the cache can change the verdict.
- Fuel does not limit all work. Some invalid inputs can run for minutes.
- Native `div`, `mod`, `shiftRight` and `gcd` start after their theorems in the export.
- `land`, `lor`, `xor` and `log2` have no native arithmetic. They reduce by
  their definitions.
