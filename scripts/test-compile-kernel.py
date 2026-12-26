#!/usr/bin/env python3
"""Test the kernel compiler against the Lucash interpreter.

Random arithmetic must give the same output from the compiled program and
from the interpreter. Text outside the accepted subset must stop the compiler.
"""
import argparse
import concurrent.futures
import pathlib
import random
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
MODULES = ("rules", "arena", "natural", "check", "inductive", "primitive", "certificate", "load", "verify", "machine", "digest")
BINARY = ("+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "==", "!=", "<", "<=", ">", ">=", "&&", "||")
EDGES = (0, 1, 2, 3, 7, 30, 31, 62, 63, 255, 65535, 4294967295, 1073741823, 6364136223846793005, 9223372036854775807)

REFUSED = {
    "assignment in a condition": "  if (( first = 1 )); then\n    return 1\n  fi\n  return 0\n",
    "comparison as a statement": "  (( first == 1 ))\n  return 0\n",
    "undeclared variable": "  (( missing = 1 ))\n  return 0\n",
    "undeclared array": "  (( missing[0] = 1 ))\n  return 0\n",
    "constant assignment": "  (( zeroLevel = 2 ))\n  return 0\n",
    "local hides a global": "  local fuel: number = 1\n  return 0\n",
    "repeated local": "  local first: number = 1\n  local first: number = 2\n  return 0\n",
    "external command": "  rm file\n  return 0\n",
    "command substitution": "  local first: number = \"$(date)\"\n  return 0\n",
    "octal literal": "  local first: number = \"$((010))\"\n  return 0\n",
    "wide literal": "  local first: number = \"$((9223372036854775808))\"\n  return 0\n",
    "power operator": "  local first: number = \"$((2 ** 3))\"\n  return 0\n",
    "missing return": "  (( fuel = 1 ))\n",
    "other status": "  return 3\n",
    "two chain operators": "  accelerated 1 || accelerated 2 || return 1\n  return 0\n",
    "wrong argument count": "  accelerated 1 2\n  return 0\n",
    "message with a variable": "  reject \"value $fuel\"\n",
    "array clear": "  work=()\n  return 0\n",
    "host call outside the machine module": "  host_finish 0\n  return 0\n",
    "store to the input line": "  (( lineBytes[0] = 1 ))\n  return 0\n",
    "break outside a loop": "  break\n  return 0\n",
    "text after the body": "  return 0\n  fi\n  return 0\n",
    "joined text parts": "  at_text \"foo\"bar\n  return 0\n",
    "two quoted texts": "  expect_text \"a\"\"b\"\n  return 0\n",
    "text that is not ASCII": "  at_text \"\u00e9\"\n  return 0\n",
    "local in a branch": "  if (( fuel == 1 )); then\n    local first: number = 1\n  fi\n  return 0\n",
    "local in a loop": "  while (( fuel == 1 )); do\n    local first: number = 1\n  done\n  return 0\n",
    "local after an operator": "  (( fuel == 1 )) && local first: number = 1\n  return 0\n",
    "arguments of save_state": "  save_state 1\n  return 0\n",
    "empty branch": "  if (( fuel == 1 )); then\n  fi\n  return 0\n",
    "empty else": "  if (( fuel == 1 )); then\n    (( fuel = 1 ))\n  else\n  fi\n  return 0\n",
    "empty loop": "  while (( fuel == 1 )); do\n  done\n  return 0\n",
    "two semicolons": "  (( fuel = 1 ));; (( fuel = 2 ))\n  return 0\n",
    "semicolon after then": "  if (( fuel == 1 )); then; (( fuel = 1 )); fi\n  return 0\n",
    "semicolon after else": "  if (( fuel == 1 )); then\n    (( fuel = 1 ))\n  else; (( fuel = 2 )); fi\n  return 0\n",
    "semicolon after do": "  while (( fuel == 1 )); do; (( fuel = 2 )); done\n  return 0\n",
    "option of echo": "  echo \"-n\"\n  return 0\n",
    "leading semicolon": "  ; return 0\n",
    "case statement": "  case 1 in\n  esac\n  return 0\n",
}


def rule(body, contract="  ensures result || !result\n"):
    return f"function sample(first: number): boolean\n{contract}{{\n{body}}}\n"


TOP_LEVEL = {
    "constant with the name of a variable": "const fuel: number = 1\n",
    "constant with the name of an array": "const nodeBound: number = 1\n",
    "octal constant": "const octalConstant: number = 010\n",
    "octal variable": "declare -gi octalVariable=08\n",
    "variable without a value": "declare -gi emptyVariable\n",
    "declaration without a name": "declare -gi \n",
    "comma after the last parameter": "function sample(first: number, ): boolean {\n  return 0\n}\n",
    "function with the name of a command": "function save_state(): boolean {\n  return 0\n}\n",
    "wide variable": "declare -gi wideVariable=9223372036854775808\n",
    "array larger than a memory": "declare -ga largeArray\n",
    "copied array larger than half a memory": "declare -ga largeCopy\n",
    "wide constant": "const wideConstant: number = 9223372036854775808\n",
}
RULES = {
    "rule with a condition for its callers": (rule("  if (first < 1) {\n    return 0\n  }\n  return 1\n", "  requires first > 0\n  ensures result == (first < 1)\n"), "only ensures clauses"),
    "rule without a contract": (rule("  return 0\n", ""), "only ensures clauses"),
    "contract without a body": ("function sample(first: number): boolean\n  ensures result\nconst last: number = 1\n", "only ensures clauses"),
    "contract at the end": ("function sample(first: number): boolean\n  ensures result\n", "without end"),
    "contract before a brace on the same line": ("function sample(first: number): boolean\n  ensures result {\n  return 0\n}\n", "only ensures clauses"),
    "rule that reads a variable": (rule("  if (first < fuel) {\n    return 0\n  }\n  return 1\n"), "cannot use fuel"),
    "rule that reads a constant": (rule("  if (first < zeroLevel) {\n    return 0\n  }\n  return 1\n"), "cannot use zeroLevel"),
    "rule that reads an array": (rule("  if (work[first] < 1) {\n    return 0\n  }\n  return 1\n"), "cannot use work"),
    "rule with a shell test": (rule("  if (( first < 1 )); then\n    return 0\n  fi\n  return 1\n"), "cannot contain"),
    "rule with an effect": (rule("  (( fuel = 1 ))\n  return 0\n"), "cannot contain"),
    "rule with a call": (rule("  spend\n  return 0\n"), "cannot contain"),
    "rule with a bit operator": (rule("  if ((first & 1) == 1) {\n    return 0\n  }\n  return 1\n"), "cannot use &"),
    "rule with a division": (rule("  if (first / 2 == 1) {\n    return 0\n  }\n  return 1\n"), "cannot use /"),
    "rule with an unknown factor": (rule("  if (first * first == 1) {\n    return 0\n  }\n  return 1\n"), "only by a positive literal"),
    "rule with a number as its condition": (rule("  if (first) {\n    return 0\n  }\n  return 1\n"), "must be a comparison"),
    "rule with another status": (rule("  return 2\n"), "cannot contain return 2"),
    "rule without a last return": (rule("  if (first < 1) {\n    return 0\n  }\n"), "must end with return"),
    "rule with text after the return": (rule("  return 0\n  return 1\n"), "cannot contain"),
    "rule with an open block": (rule("  if (first < 1) {\n    return 0\n  return 1\n"), "must have one return"),
    "rule with an empty block": (rule("  if (first < 1) {\n  }\n  return 1\n"), "must have one return"),
    "rule block that does not return": (rule("  if (first < 1) {\n    const next: number = first\n  }\n  return 1\n"), "cannot contain const"),
    "rule with a repeated constant": (rule("  const first: number = 1\n  return 0\n"), "repeated constant first"),
    "typed condition outside a rule": ("function sample(first: number): boolean {\n  if (first < 1) {\n    return 0\n  }\n  return 1\n}\n", "command (first < 1) {"),
    "rule with a negation": (rule("  if (-first < 0) {\n    return 0\n  }\n  return 1\n"), "cannot negate"),
    "rule that reads a variable with the name end": ("declare -gi end=5\n" + rule("  if (first < end) {\n    return 0\n  }\n  return 1\n"), "cannot use end"),
    "rule with the opposite of a number": (rule("  if (!first) {\n    return 0\n  }\n  return 1\n"), "mixes a number and a comparison"),
    "rule with a number after an operator": (rule("  if (first < 1 && first) {\n    return 0\n  }\n  return 1\n"), "mixes a number and a comparison"),
    "rule with a number before an operator": (rule("  if (first || first < 1) {\n    return 0\n  }\n  return 1\n"), "mixes a number and a comparison"),
    "rule with a sum of a comparison": (rule("  if ((first < 1) + 1 == 2) {\n    return 0\n  }\n  return 1\n"), "mixes a number and a comparison"),
    "rule with two comparisons in a row": (rule("  if (first < 2 < 3) {\n    return 0\n  }\n  return 1\n"), "mixes a number and a comparison"),
    "rule constant with a comparison": (rule("  const next: number = first < 1\n  return 0\n"), "constant must be a number"),
    "empty contract": (rule("  return 0\n", "  ensures \n"), "only ensures clauses"),
    "contract with a brace": (rule("  return 0\n", "  ensures result { }\n"), "only ensures clauses"),
    "contract with a condition in parentheses": (rule("  return 0\n", "  ensures result requires(first > 0)\n"), "only ensures clauses"),
    "contract with a condition after a tab": (rule("  return 0\n", "  ensures result\trequires first > 0\n"), "only ensures clauses"),
    "contract with a condition on the same line": (rule("  return 0\n", "  ensures result requires first > 0\n"), "only ensures clauses"),
}
STORAGE = {
    "repeated storage row": "nodeBound u8 29\n",
    "unknown storage option": "work i64 24 share\n",
    "unknown storage width": "work u7 24\n",
    "last storage row without a line end": "work u7 24",
}


LARGE_ROWS = {"largeArray": "largeArray u8 41 frozen\n", "largeCopy": "largeCopy u32 30 copied\n"}


def write_kernel(folder, body, sample="", last=""):
    for name in MODULES:
        text = (ROOT / "kernel" / f"{name}.lsh").read_text()
        if name == "verify":
            text = text[:text.index("function main(): boolean {")] + body
        if name == "arena":
            first, rest = text.split("\n", 1)
            text = f"{first}\n{sample}{rest}"
        if name == "digest":
            text += last
        (folder / f"{name}.lsh").write_text(text)
    (folder / "storage.txt").write_text((ROOT / "kernel/storage.txt").read_text())


def compile_kernel(folder, output):
    return subprocess.run(["lucash", str(ROOT / "scripts/compile-kernel.lsh"), str(folder), str(output)], capture_output=True, text=True)


def run_kernel(program, path):
    return subprocess.run(["lucash", str(ROOT / "scripts/run-kernel.lsh"), str(program), str(path)], capture_output=True, text=True, timeout=60)


def expression(source, depth):
    shape = source.random()
    if depth == 0 or shape < 0.15:
        return source.choice(["first", "second", "third", "work[2]", "work[first & 3]", str(source.choice(EDGES))])
    if shape < 0.25:
        return f"{source.choice(['-', '~', '!'])}({expression(source, depth - 1)})"
    if shape < 0.35:
        return f"({expression(source, depth - 1)} ? {expression(source, depth - 1)} : {expression(source, depth - 1)})"
    operator = source.choice(BINARY)
    left, right = expression(source, depth - 1), expression(source, depth - 1)
    if operator in ("<<", ">>"):
        return f"(({left}) {operator} (({right}) & 63))"
    if operator in ("/", "%"):
        return f"(({left}) {operator} ((({right}) & 1048575) + 1))"
    if source.random() < 0.5:
        return f"{left} {operator} {right}"
    return f"({left}) {operator} ({right})"


def rule_number(source, depth):
    if depth == 0 or source.random() < 0.3:
        return source.choice(["first", "second", "third", "middle", str(source.choice([0, 1, 48, 65535, 1114111, 4294967298]))])
    if source.random() < 0.2:
        return f"({rule_number(source, depth - 1)}) * {source.choice([1, 2, 1024])}"
    return f"{rule_number(source, depth - 1)} {source.choice('+-')} ({rule_number(source, depth - 1)})"


def rule_test(source, depth):
    shape = source.random()
    if depth == 0 or shape < 0.3:
        return f"{rule_number(source, 2)} {source.choice(['==', '!=', '<', '<=', '>', '>='])} {rule_number(source, 2)}"
    if shape < 0.45:
        return f"!({rule_test(source, depth - 1)})"
    operator = source.choice(["&&", "||"])
    return f"({rule_test(source, depth - 1)}) {operator} {rule_test(source, depth - 1)}"


def random_rule(source, number):
    verdict = source.choice([0, 1])
    return f"""function rule{number}(first: number, second: number, third: number): boolean
  ensures result || !result
{{
  const middle: number = first - second
  if ({rule_test(source, 2)}) {{
    return {verdict}
  }}
  if ({rule_test(source, 2)}) {{
    return {1 - verdict}
  }}
  return {verdict}
}}
"""


def arithmetic(source, count):
    rules = [random_rule(source, number) for number in range(20)]
    lines = [*rules, "function main(): boolean {", "  local first: number = 0", "  local second: number = 0", "  local third: number = 0", "  local value: number = 0"]
    for number in range(count):
        first, second, third = (source.choice([source.choice(EDGES), source.getrandbits(63), source.getrandbits(20)]) * source.choice([1, -1]) for _ in range(3))
        lines.append(f"  (( first = {first}, second = {second}, third = {third}, work[0] = third, work[1] = first, work[2] = second, work[3] = {number} ))")
        lines.append(f"  (( value = {expression(source, 3)} ))")
        lines.append(f"  if (( {expression(source, 2)} )); then")
        lines.append("    (( value ^= 5 ))")
        lines.append("  fi")
        first, second, third = (source.choice([source.choice([0, 1, 48, 65535]), source.getrandbits(40), -source.getrandbits(40)]) for _ in range(3))
        lines.append(f"  if rule{number % 20} {first} {second} {third}; then")
        lines.append("    (( value ^= 9 ))")
        lines.append("  fi")
        lines.append(f'  echo "{number} $value"')
    return "\n".join([*lines, "  return 0", "}", ""])


def interpret(body, folder):
    text = re.sub(r"\bmain\(\)", "main()", body)
    path = folder / "program.lsh"
    path.write_text("# typed: strong\ndeclare -ga work\n" + text + "main\n")
    return subprocess.run(["lucash", str(path)], capture_output=True, text=True)


FAULTS = {
    "narrow value": ("(( nodeBound[1] = 65536 ))", "value 65536 does not fit in nodeBound"),
    "negative value": ("(( nodeLeft[1] = -1 ))", "value -1 does not fit in nodeLeft"),
    "index after the end": ("(( nodeBound[1 << 40] = 1 ))", "array index 1099511627776 is out of bounds for nodeBound"),
    "first index after the end": ("(( nodeBound[1 << 29] = 1 ))", "array index 536870912 is out of bounds for nodeBound"),
    "negative index": ("(( nodeBound[-1] = 1 ))", "array index -1 is out of bounds for nodeBound"),
    "load after the end": ("(( result = nodeBound[1 << 29] ))", "array index 536870912 is out of bounds for nodeBound"),
    "load after the line": ("(( result = lineBytes[0] ))", "array index 0 is out of bounds for lineBytes"),
    "remainder by zero": ("(( result = 1 % workSize ))", "division by zero"),
    "long shift": ("(( result = 1 << (64 + workSize) ))", "shift out of range"),
    "negative shift": ("(( result = 1 >> (workSize - 1) ))", "shift out of range"),
    "division by zero": ("(( result = 1 / workSize ))", "division by zero"),
    "cache store before the workers": ("(( inferChecked[1] = 1 ))", "a store at the wrong time to inferChecked"),
}
WORKER_FAULTS = {
    "narrow value in a worker": ("(( nodeBound[nodeCount] = 65536 ))", "value 65536 does not fit in nodeBound"),
    "loaded table in a worker": ("(( constantType[1] = 1 ))", "a store at the wrong time to constantType"),
    "loaded expression in a worker": ("(( nodeLeft[0] = 1 ))", "array index 0 is out of bounds for nodeLeft"),
    "expression of another worker": ("(( nodeLeft[nodeLow + nodeSpan] = 1 ))", "is out of bounds for nodeLeft"),
    "endless recursion": ("faulty_work", "the Wasm program stopped"),
}


RULE_FAULTS = {
    "sum": ("first + 1 > 0", "9223372036854775807"),
    "negative sum": ("first + first < 0", "-9223372036854775807"),
    "difference": ("first - 2 < 0", "-9223372036854775807"),
    "difference from zero": ("0 - first > 0", "$((-9223372036854775807 - 1))"),
    "product": ("first * 1024 > 0", "18014398509481984"),
}


def refused_programs():
    for label, text in REFUSED.items():
        yield label, "function sample(): boolean {\n" + text + "}\n", "", ""
    for label, text in TOP_LEVEL.items():
        yield label, text, "".join(row for name, row in LARGE_ROWS.items() if name in text), ""
    for label, (text, message) in RULES.items():
        yield label, text, "", message
    for label, row in STORAGE.items():
        yield label, "", row, ""


def faulty_programs():
    for label, (statement, message) in FAULTS.items():
        yield label, f"function main(): boolean {{\n  {statement}\n  return 0\n}}\n", message
    for label, (test, value) in RULE_FAULTS.items():
        text = rule(f"  if ({test}) {{\n    return 0\n  }}\n  return 1\n")
        yield f"rule with a large {label}", f'{text}function main(): boolean {{\n  sample "{value}" || return 0\n  return 0\n}}\n', "a rule exceeds 63 bits"
    for label, (statement, message) in WORKER_FAULTS.items():
        worker = f"function faulty_work(): boolean {{\n  next_job || return 0\n  {statement}\n  return 0\n}}\n\n"
        if statement == "faulty_work":
            worker = "function faulty_work(): boolean {\n  faulty_work\n  return 0\n}\n\n"
        jobs = "  (( declarationCount = 1, firstDeclaration = 1, lastDeclaration = 1 ))\n"
        yield label, f"{worker}function main(): boolean {{\n{jobs}  run_workers 1 faulty_work\n  return 0\n}}\n", message


def check_refused(case):
    label, sample, row, message = case
    first, last = ("", sample) if label == "contract at the end" else (sample, "")
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        write_kernel(folder, "function main(): boolean {\n  return 0\n}\n", first, last)
        with (folder / "storage.txt").open("a") as storage:
            storage.write(row)
        built = compile_kernel(folder, folder / "refused.wasm")
    return [] if built.returncode == 1 and str(folder) in built.stderr and message in built.stderr else [f"refused {label}: status {built.returncode}: {built.stderr[:300]}"]


def check_fault(case):
    label, body, message = case
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        write_kernel(folder, body)
        (folder / "input").write_text("x\n")
        built = compile_kernel(folder, folder / "fault.wasm")
        done = run_kernel(folder / "fault.wasm", folder / "input")
    return [] if built.returncode == 0 and not built.stderr and done.returncode == 2 and message in done.stderr else [f"fault {label}: status {done.returncode}: {built.stderr}{done.stderr}"]


def check_edges():
    """Check the limit of a text test, a second host array, and a failed write."""
    body = """function main(): boolean {
  (( cursor = 9223372036854775807, lineStart = 131073, hostBytes[131072] = 97 ))
  if at_text "a"; then
    echo "wrong text"
  fi
  (( hostBytes[1000000] = 5 ))
  echo "last $((hostBytes[1000000]))"
  return 0
}
"""
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        write_kernel(folder, body, "declare -ga smallHost\n")
        with (folder / "storage.txt").open("a") as storage:
            storage.write("smallHost u8 16 host\n")
        (folder / "input").write_text("x\n")
        built = compile_kernel(folder, folder / "edges.wasm")
        done = run_kernel(folder / "edges.wasm", folder / "input")
        unwritten = compile_kernel(folder, folder / "missing" / "edges.wasm")
        (folder / "digest.lsh").unlink()
        unread = compile_kernel(folder, folder / "unread.wasm")
    failures = [] if (built.returncode, done.returncode, done.stdout) == (0, 0, "last 5\n") else [f"edges: status {done.returncode}: {built.stderr}{done.stdout}{done.stderr}"]
    if "cannot read" not in unread.stderr or not unread.returncode:
        failures.append(f"edges: a missing module gives status {unread.returncode}: {unread.stderr}")
    return failures + ([] if unwritten.returncode else ["edges: a failed write gives the status 0"])


def check_arithmetic(case):
    seed, count = case
    failures = []
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        body = arithmetic(random.Random(seed), count)
        write_kernel(folder, body)
        (folder / "input").write_text("x\n")
        built = compile_kernel(folder, folder / "program.wasm")
        compiled = run_kernel(folder / "program.wasm", folder / "input")
        interpreted = interpret(body, folder)
    if built.returncode or built.stderr or compiled.returncode or interpreted.returncode or compiled.stderr:
        failures.append(f"arithmetic {seed}: {built.stderr[:300]}{compiled.stderr[:300]}{interpreted.stderr[:300]}")
    if len(interpreted.stdout.splitlines()) != count:
        failures.append(f"arithmetic {seed}: the interpreter printed {len(interpreted.stdout.splitlines())} lines")
    if compiled.stdout != interpreted.stdout:
        pairs = zip(compiled.stdout.splitlines(), interpreted.stdout.splitlines())
        failures.append(f"arithmetic {seed} differs: {[pair for pair in pairs if pair[0] != pair[1]][:3]}")
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=1500)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=8)
    options = parser.parse_args()
    parts = [(options.seed * 1000 + part, min(300, options.count - start)) for part, start in enumerate(range(0, options.count, 300))]
    refused, faults = list(refused_programs()), list(faulty_programs())
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        results = [pool.submit(check_arithmetic, case) for case in parts]
        results += [pool.submit(check_refused, case) for case in refused]
        results += [pool.submit(check_fault, case) for case in faults]
        results.append(pool.submit(check_edges))
        failures = [failure for result in results for failure in result.result()]
    for failure in failures:
        print(f"FAIL {failure}")
    print(f"{sum(size for _, size in parts)} random programs, {len(refused)} refused programs, {len(faults)} faults, {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
