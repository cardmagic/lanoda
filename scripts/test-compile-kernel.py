#!/usr/bin/env python3
"""Test the kernel compiler against the Lucash interpreter.

Random arithmetic must give the same output from the compiled program and
from the interpreter. Text outside the accepted subset must stop the compiler.
"""
import argparse
import pathlib
import random
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
MODULES = ("arena", "natural", "check", "inductive", "primitive", "certificate", "load", "verify")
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
    "joined text parts": "  at_text \"foo\"bar\n  return 0\n",
    "two quoted texts": "  expect_text \"a\"\"b\"\n  return 0\n",
    "case statement": "  case 1 in\n  esac\n  return 0\n",
}


TOP_LEVEL = {
    "constant with the name of a variable": "const fuel: number = 1\n",
    "constant with the name of an array": "const nodeBound: number = 1\n",
    "wide constant": "const wideConstant: number = 9223372036854775808\n",
}
STORAGE = {
    "repeated storage row": "nodeBound u8 29\n",
    "unknown storage option": "work i64 24 share\n",
    "unknown storage width": "work u7 24\n",
}


def write_kernel(folder, body):
    for name in MODULES:
        text = (ROOT / "kernel" / f"{name}.lsh").read_text()
        if name == "verify":
            text = text[:text.index("function main(): boolean {")] + body
        (folder / f"{name}.lsh").write_text(text)
    (folder / "storage.txt").write_text((ROOT / "kernel/storage.txt").read_text())


def compile_kernel(folder, output, *options):
    return subprocess.run([sys.executable, str(ROOT / "scripts/compile-kernel.py"), "--kernel", str(folder), "--output", str(output), *options], capture_output=True, text=True)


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


def arithmetic(source, count):
    lines = ["function main(): boolean {", "  local first: number = 0", "  local second: number = 0", "  local third: number = 0", "  local value: number = 0"]
    for number in range(count):
        first, second, third = (source.choice([source.choice(EDGES), source.getrandbits(63), source.getrandbits(20)]) * source.choice([1, -1]) for _ in range(3))
        lines.append(f"  (( first = {first}, second = {second}, third = {third}, work[0] = third, work[1] = first, work[2] = second, work[3] = {number} ))")
        lines.append(f"  (( value = {expression(source, 3)} ))")
        lines.append(f"  if (( {expression(source, 2)} )); then")
        lines.append("    (( value ^= 5 ))")
        lines.append("  fi")
        lines.append(f'  echo "{number} $value"')
    return "\n".join([*lines, "  return 0", "}", ""])


def interpret(body, folder):
    text = re.sub(r"\bmain\(\)", "main()", body)
    path = folder / "program.lsh"
    path.write_text("# typed: strong\ndeclare -ga work\n" + text + "main\n")
    return subprocess.run(["lucash", str(path)], capture_output=True, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=1500)
    parser.add_argument("--seed", type=int, default=1)
    options = parser.parse_args()
    failures = []
    with tempfile.TemporaryDirectory() as scratch:
        scratch = pathlib.Path(scratch)
        folder = scratch / "kernel"
        folder.mkdir()
        (scratch / "input").write_text("x\n")
        body = arithmetic(random.Random(options.seed), options.count)
        write_kernel(folder, body)
        for mode in ([], ["--debug"]):
            built = compile_kernel(folder, scratch / "program", *mode)
            if built.returncode:
                raise SystemExit(built.stderr)
            compiled = subprocess.run([str(scratch / "program"), str(scratch / "input")], capture_output=True, text=True)
            interpreted = interpret(body, scratch)
            if compiled.returncode or interpreted.returncode:
                failures.append(f"arithmetic {mode} status: {compiled.returncode} and {interpreted.returncode}")
            if compiled.stderr:
                failures.append(f"compiled arithmetic {mode}: {compiled.stderr[:300]}")
            if len(interpreted.stdout.splitlines()) != options.count:
                failures.append(f"interpreter: {interpreted.stderr[:300]}")
            pairs = zip(compiled.stdout.splitlines(), interpreted.stdout.splitlines())
            different = [pair for pair in pairs if pair[0] != pair[1]]
            if different or compiled.stdout != interpreted.stdout:
                failures.append(f"arithmetic {mode} differs: {different[:3]}")
        for label, text in REFUSED.items():
            write_kernel(folder, "function sample(): boolean {\n" + text + "}\n\nfunction main(): boolean {\n  sample\n  return 0\n}\n")
            if compile_kernel(folder, scratch / "refused").returncode == 0:
                failures.append(f"the compiler accepted: {label}")
        for label, text in TOP_LEVEL.items():
            write_kernel(folder, text + "\nfunction main(): boolean {\n  return 0\n}\n")
            if compile_kernel(folder, scratch / "refused").returncode == 0:
                failures.append(f"the compiler accepted: {label}")
        for label, row in STORAGE.items():
            write_kernel(folder, "function main(): boolean {\n  return 0\n}\n")
            with (folder / "storage.txt").open("a") as storage:
                storage.write(row)
            if compile_kernel(folder, scratch / "refused").returncode == 0:
                failures.append(f"the compiler accepted: {label}")
        faults = {
            "narrow value": ("(( nodeBound[1] = 65536 ))", "does not fit"),
            "negative value": ("(( nodeLeft[1] = -1 ))", "does not fit"),
            "index after the end": ("(( nodeBound[1 << 40] = 1 ))", "index"),
            "negative index": ("(( nodeBound[-1] = 1 ))", "index"),
            "remainder by zero": ("(( result = 1 % workSize ))", "division"),
            "long shift": ("(( result = 1 << (64 + workSize) ))", "shift"),
            "negative shift": ("(( result = 1 >> (workSize - 1) ))", "shift"),
            "fault in a worker": ("run_workers 1 faulty_work", "does not fit"),
            "division by zero": ("(( result = 1 / workSize ))", "division"),
        }
        for label, (statement, message) in faults.items():
            worker = "function faulty_work(): boolean {\n  next_job || return 0\n  (( nodeBound[1] = 65536 ))\n  return 0\n}\n\n"
            jobs = "  (( declarationCount = 1, firstDeclaration = 1, lastDeclaration = 1 ))\n"
            write_kernel(folder, f"{worker}function main(): boolean {{\n{jobs}  {statement}\n  return 0\n}}\n")
            built = compile_kernel(folder, scratch / "fault")
            done = subprocess.run([str(scratch / "fault"), str(scratch / "input")], capture_output=True, text=True, timeout=20)
            if built.returncode or done.returncode != 2 or message not in done.stderr:
                failures.append(f"fault {label}: status {done.returncode}: {built.stderr}{done.stderr}")
    for failure in failures:
        print(f"FAIL {failure}")
    print(f"{options.count} random programs, {len(REFUSED) + len(TOP_LEVEL) + len(STORAGE)} refused programs, {len(faults)} faults, {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
