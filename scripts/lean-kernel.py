#!/usr/bin/env python3
"""Write the restricted Lucash kernel as Lean data for the soundness proof.

The accepted subset is the subset of compiler/*.lsh. Each construct that is
not in the subset stops the program. A host command becomes a call without a
function, which the Lean semantics gives no meaning. No theorem can use such a
run.
"""
import argparse
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z0-9_]*)|(<<=|>>=|\+\+|--|<=|>=|==|!=|&&|\|\||<<|>>|[-+*/%&|^]=|[-+*/%&|^~!<>=?:,()\[\]]))")
BINARY = [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", "<=", ">", ">="], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]
ASSIGN = {"=", "+=", "-=", "*=", "|=", "&=", "^="}
MODULES = ["arena", "natural", "check", "inductive", "primitive", "certificate", "load", "verify"]
MACHINE = ["start_worker"]
HOST_MODULES = {"host", "machine", "digest", "main"}
HOST = {"next_line", "input_digest", "next_job", "next_input", "renew_worker", "at_text", "expect_text", "put_byte", "run_workers"}
WIDTHS = {"u8": (0, 255), "u16": (0, 65535), "u32": (0, 4294967295), "i64": (-(1 << 63), (1 << 63) - 1)}
CLASSES = {"scratch", "frozen", "result", "copied", "host", "window", "region"}


class Unsupported(Exception):
    pass


def quoted(name):
    return f'"{name}"'


def sequence(items):
    if not items:
        return ".skip"
    if len(items) == 1:
        return items[0]
    return f"(.seq {items[0]} {sequence(items[1:])})"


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
        if level == len(BINARY):
            return self.unary()
        left = self.binary(level + 1)
        while self.peek() in BINARY[level]:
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
        if not IDENT.fullmatch(token):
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

    def keyword(self, name):
        text = self.commands[self.at]
        if text == name:
            self.at += 1
        elif text.startswith(name + " ") and name in ("then", "else", "do"):
            self.commands[self.at] = text[len(name):].strip()
        else:
            raise Unsupported(f"expected {name}, got {text!r}")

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
        if words[0] in HOST:
            return f'(.call "host {words[0]}" [])'
        if not IDENT.fullmatch(words[0]):
            raise Unsupported(f"command {text!r}")
        self.unit.called.add((words[0], len(words) - 1))
        return f"(.call {quoted(words[0])} [{', '.join(self.argument(word) for word in words[1:])}])"

    def condition(self, text):
        chain = split_chain(text)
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
        chain = split_chain(text)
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
                    unit.arrays[name] = unit.storage.get(name, ("i64", 1 << 24))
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


def read_storage(path):
    storage = {}
    for line in path.read_text().splitlines():
        words = line.split()
        if not words:
            continue
        name, width, bits = words[0], words[1], int(words[2])
        if width not in WIDTHS or name in storage or words[3:] and words[3] not in CLASSES:
            raise SystemExit(f"{path}: invalid storage row {line!r}")
        storage[name] = (width, 1 << bits)
    return storage


def emit(unit):
    lines = ["import Lanoda.Shell.Semantics", "namespace Lanoda.Shell.Kernel", ""]
    names = []
    for path, line, name, parameters, commands in unit.bodies:
        try:
            body = Body(unit, Scope(unit, parameters), commands).lean()
        except Unsupported as error:
            raise SystemExit(f"{path}:{line}: function {name}: {error}")
        names.append(name)
        params = ", ".join(map(quoted, parameters))
        lines += [f"def f_{name} : Function where", f"  params := [{params}]", f"  body := {body}", ""]
    wrong = {call for call in unit.called if call[0] not in names or unit.functions[call[0]] != call[1]}
    if wrong:
        raise SystemExit(f"calls without a function: {sorted(wrong)}")
    lines += ["def function : String → Option Function"]
    lines += [f"  | {quoted(name)} => some f_{name}" for name in names]
    lines += ["  | _ => none", "", "def width : String → Width"]
    for name, (kind, capacity) in sorted(unit.arrays.items()):
        low, high = WIDTHS[kind]
        lines.append(f"  | {quoted(name)} => ⟨{capacity}, {low}, {high}⟩")
    lines += ["  | _ => ⟨0, 0, 0⟩", "", "def program : Program := ⟨function, width⟩", "", "end Lanoda.Shell.Kernel"]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", type=pathlib.Path, default=ROOT / "kernel")
    parser.add_argument("--output", type=pathlib.Path, default=ROOT / "soundness/Lanoda/Shell/Kernel.lean")
    parser.add_argument("--check", action="store_true", help="fail when the file is not current")
    options = parser.parse_args()
    unknown = {path.stem for path in options.kernel.glob("*.lsh")} - HOST_MODULES - set(MODULES)
    if unknown:
        raise SystemExit(f"kernel files without a place in the proof: {sorted(unknown)}")
    unit = Unit(read_storage(options.kernel / "storage.txt"))
    for name in sorted(MODULES):
        read_module(unit, options.kernel / f"{name}.lsh")
    machine = options.kernel / "machine.lsh"
    if machine.exists():
        kept = list(unit.bodies)
        read_module(unit, machine)
        unit.bodies = kept + [body for body in unit.bodies[len(kept):] if body[2] in MACHINE]
    text = emit(unit)
    if options.check:
        if options.output.read_text() != text:
            raise SystemExit(f"{options.output} is not current; run scripts/lean-py")
        return
    options.output.write_text(text)


if __name__ == "__main__":
    main()
