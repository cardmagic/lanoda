#!/usr/bin/env python3
"""Write the restricted Lucash kernel as Lean data for the soundness proof.

The reader is the reader of compile-kernel.py, so the proof and the compiled
kernel start from the same commands. A host command becomes `Stmt.host`, which
the Lean semantics gives no meaning. No theorem can use such a run.
"""
import argparse
import importlib.util
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location("compile_kernel", ROOT / "scripts/compile-kernel.py")
kernel = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(kernel)
Unsupported = kernel.Unsupported


def quoted(name):
    return f'"{name}"'


def sequence(items):
    if not items:
        return ".skip"
    if len(items) == 1:
        return items[0]
    return f"(.seq {items[0]} {sequence(items[1:])})"


class Expression(kernel.Expression):
    def variable(self, name):
        return f"(.loc {quoted(name)})" if name in self.scope.locals else f"(.glob {quoted(name)})"

    def store(self, name, index, operator, value):
        value = "(.lit 1)" if value == "1" else value
        if index is None:
            self.scope.need_scalar(name, True)
            if operator != "=":
                value = f"(.bin {quoted(operator[0])} {self.variable(name)} {value})"
            kind = "setLoc" if name in self.scope.locals else "setGlob"
            return f"(.{kind} {quoted(name)} {value})"
        self.scope.need_array(name)
        if operator != "=":
            value = f"(.bin {quoted(operator[0])} (.load {quoted(name)} {index}) {value})"
        return f"(.store {quoted(name)} {index} {value})"

    def ternary(self):
        condition = self.binary(0)
        if self.peek() != "?":
            return condition
        self.take()
        yes = self.ternary()
        self.take(":")
        return f"(.cond {condition} {yes} {self.ternary()})"

    def binary(self, level):
        if level == len(kernel.BINARY):
            return self.unary()
        left = self.binary(level + 1)
        while self.peek() in kernel.BINARY[level]:
            operator = self.take()
            left = f"(.bin {quoted(operator)} {left} {self.binary(level + 1)})"
        return left

    def unary(self):
        token = self.take()
        if token in ("-", "~", "!"):
            return f"(.un {quoted(token)} {self.unary()})"
        if token == "(":
            value = self.ternary()
            self.take(")")
            return value
        if token.isdigit():
            if len(token) > 1 and token[0] == "0" or int(token) >= 1 << 63:
                raise Unsupported(f"literal {token}")
            return f"(.lit {token})"
        if not kernel.IDENT.fullmatch(token):
            raise Unsupported(f"unexpected {token!r}")
        if self.peek() == "[":
            self.scope.need_array(token)
            self.take()
            index = self.ternary()
            self.take("]")
            return f"(.load {quoted(token)} {index})"
        self.scope.need_scalar(token, False)
        if token in self.scope.unit.constants:
            return f"(.lit ({self.scope.unit.constants[token]}))"
        return self.variable(token)


class Body(kernel.Body):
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
        words = kernel.split_words(text)
        if words[0] in kernel.HOST or words[0] in ("at_text", "expect_text", "put_byte", "run_workers"):
            return f'(.call "host {words[0]}" [])'
        if not kernel.IDENT.fullmatch(words[0]):
            raise Unsupported(f"command {text!r}")
        self.unit.called.add((words[0], len(words) - 1))
        return f"(.call {quoted(words[0])} [{', '.join(self.argument(word) for word in words[1:])}])"

    def condition(self, text):
        chain = kernel.split_chain(text)
        if chain:
            name = "and" if chain[1] == "&&" else "or"
            return f"(.{name} {self.condition(chain[0])} {self.condition(chain[2])})"
        if text.startswith("! "):
            return f"(.not {self.condition(text[2:].strip())})"
        match = re.fullmatch(r"\(\((.*)\)\)", text)
        if match:
            return f"(.arith {Expression(match.group(1), self.scope).pure()})"
        return self.call(text)

    def simple(self, text):
        chain = kernel.split_chain(text)
        if chain:
            left, operator, right = chain
            test, action = self.condition(left), self.simple(right)
            return f"(.ite {test} {action} .skip)" if operator == "&&" else f"(.ite {test} .skip {action})"
        if text == "break":
            return ".brk"
        if text == "continue":
            return ".cont"
        match = re.fullmatch(r"return ([01])", text)
        if match:
            return f"(.ret {match.group(1)})"
        match = re.fullmatch(r"\(\((.*)\)\)", text)
        if match:
            return sequence(Expression(match.group(1), self.scope).statements())
        match = re.fullmatch(r"local ([A-Za-z_]\w*): number = (.+)", text)
        if match:
            value = self.argument(match.group(2))
            if match.group(1) in self.scope.locals:
                raise Unsupported(f"repeated local {match.group(1)}")
            self.scope.locals.add(match.group(1))
            return f"(.setLoc {quoted(match.group(1))} {value})"
        match = re.fullmatch(r"([A-Za-z_]\w*)=\(\)", text)
        if match:
            self.scope.need_array(match.group(1))
            return f"(.clear {quoted(match.group(1))})"
        if text.startswith("echo "):
            return '(.host "echo")'
        if text.startswith("reject "):
            return ".reject"
        return f"(.run {self.call(text)})"

    def block(self, ends, depth=0):
        output = []
        while True:
            text = self.commands[self.at]
            word = text.split(None, 1)[0]
            if word in ends:
                return sequence(output)
            self.at += 1
            if word == "if":
                output.append(self.branch(text[3:].strip()))
            elif word == "while":
                test = self.condition(text[6:].strip())
                output.append(f"(.loop {test} {self.body()} .skip)")
            elif word == "for":
                match = re.fullmatch(r"for \(\((.*?);(.*?);(.*?)\)\)", text)
                if not match:
                    raise Unsupported(f"loop {text!r}")
                output += Expression(match.group(1), self.scope).statements()
                test = f"(.arith {Expression(match.group(2), self.scope).pure()})"
                step = sequence(Expression(match.group(3), self.scope).statements())
                output.append(f"(.loop {test} {self.body()} {step})")
            else:
                output.append(self.simple(text))

    def branch(self, text):
        test = self.condition(text)
        self.keyword("then")
        yes = self.block(("elif", "else", "fi"))
        text = self.commands[self.at]
        if text.startswith("elif "):
            self.at += 1
            return f"(.ite {test} {yes} {self.branch(text[5:].strip())})"
        other = ".skip"
        if text.split(None, 1)[0] == "else":
            self.keyword("else")
            other = self.block(("fi",))
        self.keyword("fi")
        return f"(.ite {test} {yes} {other})"

    def body(self):
        self.keyword("do")
        value = self.block(("done",))
        self.keyword("done")
        return value

    def lean(self):
        value = self.block(("}",))
        if self.at != len(self.commands) - 1:
            raise Unsupported("text after the function body")
        return value


def emit(unit):
    lines = ["import Lanoda.Shell.Semantics", "namespace Lanoda.Shell.Kernel", ""]
    names = []
    for path, line, name, parameters, commands in unit.bodies:
        try:
            body = Body(unit, kernel.Scope(unit, parameters), commands).lean()
        except Unsupported as error:
            raise SystemExit(f"{path}:{line}: function {name}: {error}")
        names.append(name)
        params = ", ".join(map(quoted, parameters))
        lines += [f"def f_{name} : Function where", f"  params := [{params}]", f"  body := {body}", ""]
    lines += ["def function : String → Option Function"]
    lines += [f"  | {quoted(name)} => some f_{name}" for name in names]
    lines += ["  | _ => none", "", "def width : String → Width"]
    for name, (kind, capacity, _) in sorted(unit.arrays.items()):
        low, high = kernel.WIDTHS[kind][1:]
        low, high = (-(1 << 63), (1 << 63) - 1) if low is None else (low, high)
        lines.append(f"  | {quoted(name)} => ⟨{capacity}, {low}, {high}⟩")
    lines += ["  | _ => ⟨0, 0, 0⟩", "", "def program : Program := ⟨function, width⟩", "", "end Lanoda.Shell.Kernel"]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=pathlib.Path, default=ROOT / "soundness/Lanoda/Shell/Kernel.lean")
    parser.add_argument("--check", action="store_true", help="fail when the file is not current")
    options = parser.parse_args()
    unit = kernel.Unit(kernel.read_storage(ROOT / "kernel/storage.txt"))
    for path in sorted((ROOT / "kernel").glob("*.lsh")):
        if path.name not in ("host.lsh", "main.lsh"):
            kernel.read_module(unit, path)
    text = emit(unit)
    if options.check:
        if options.output.read_text() != text:
            raise SystemExit(f"{options.output} is not current; run scripts/lean-kernel.py")
        return
    options.output.write_text(text)


if __name__ == "__main__":
    main()
