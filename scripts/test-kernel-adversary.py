#!/usr/bin/env python3
"""Build invalid and valid exports and check the verdict of the compiled kernel.

Expected universe and arithmetic results come from Python models. They do not
come from the kernel or from Lean.
"""
import argparse
import itertools
import json
import math
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
META = '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"","version":"4.35.0"}}}'


def dump(record):
    return json.dumps(record, separators=(",", ":"), sort_keys=True, ensure_ascii=False)


class Export:
    def __init__(self, base=None):
        self.lines = [META]
        self.names, self.levels, self.nodes, self.texts = {}, {}, {}, {0: ""}
        self.name_count = self.level_count = 1
        self.node_count = 0
        if base:
            self.lines = (ROOT / "fixtures" / base).read_text(encoding="utf-8").splitlines()
            for line in self.lines[1:]:
                self.absorb(json.loads(line))

    def absorb(self, record):
        for key, table, counter in (("in", self.names, "name_count"), ("il", self.levels, "level_count"), ("ie", self.nodes, "node_count")):
            if key in record:
                position = record.pop(key)
                table.setdefault(dump(record), position)
                setattr(self, counter, position + 1)
                if key == "in":
                    part = record.get("str") or record.get("num")
                    text = str(part.get("str", part.get("i")))
                    self.texts[position] = f"{self.texts[part['pre']]}.{text}" if part["pre"] else text

    def intern(self, key, table, counter, record):
        found = table.get(dump(record))
        if found is not None:
            return found
        position = getattr(self, counter)
        table[dump(record)] = position
        setattr(self, counter, position + 1)
        self.lines.append(dump({**record, key: position}))
        return position

    def name(self, text):
        position = 0
        for part in text.split("."):
            position = self.intern("in", self.names, "name_count", {"str": {"pre": position, "str": part}})
        return position

    def level(self, term):
        if term == 0:
            return 0
        if isinstance(term, int):
            return self.intern("il", self.levels, "level_count", {"succ": self.level(term - 1)})
        if isinstance(term, str):
            return self.intern("il", self.levels, "level_count", {"param": self.name(term)})
        if term[0] == "succ":
            return self.intern("il", self.levels, "level_count", {"succ": self.level(term[1])})
        return self.intern("il", self.levels, "level_count", {term[0]: [self.level(term[1]), self.level(term[2])]})

    def node(self, record):
        return self.intern("ie", self.nodes, "node_count", record)

    def variable(self, index):
        return self.node({"bvar": index})

    def sort(self, level):
        return self.node({"sort": self.level(level)})

    def constant(self, name, *levels):
        return self.node({"const": {"name": self.name(name), "us": [self.level(level) for level in levels]}})

    def apply(self, function, *arguments):
        for argument in arguments:
            function = self.node({"app": {"arg": argument, "fn": function}})
        return function

    def binder(self, kind, domain, body):
        return self.node({kind: {"binderInfo": "default", "body": body, "name": self.name("x"), "type": domain}})

    def arrow(self, domain, body):
        return self.binder("forallE", domain, body)

    def function(self, domain, body):
        return self.binder("lam", domain, body)

    def natural(self, value):
        return self.node({"natVal": str(value)})

    def projection(self, family, index, record):
        return self.node({"proj": {"idx": index, "struct": record, "typeName": self.name(family)}})

    def raw(self, record):
        self.lines.append(record if isinstance(record, str) else dump(record))

    def parameters(self, levels):
        return [self.name(level) for level in levels]

    def theorem(self, name, kind, value, levels=()):
        self.raw({"thm": {"all": [self.name(name)], "levelParams": self.parameters(levels), "name": self.name(name), "type": kind, "value": value}})

    def definition(self, name, kind, value, levels=(), **changes):
        self.raw({"def": {"all": [self.name(name)], "hints": "abbrev", "levelParams": self.parameters(levels), "name": self.name(name), "safety": "safe", "type": kind, "value": value, **changes}})

    def opaque(self, name, kind, value, **changes):
        self.raw({"opaque": {"all": [self.name(name)], "isUnsafe": False, "levelParams": [], "name": self.name(name), "type": kind, "value": value, **changes}})

    def axiom(self, name, kind, levels=()):
        self.raw({"axiom": {"isUnsafe": False, "levelParams": self.parameters(levels), "name": self.name(name), "type": kind}})

    def inductive(self, name, kind, constructors, recursor=None, levels=(), parameters=0, indices=0, recursive=False):
        family = self.name(name)
        records = []
        for index, (label, fields, constructor_type) in enumerate(constructors):
            records.append({"cidx": index, "induct": family, "isUnsafe": False, "levelParams": self.parameters(levels), "name": self.name(f"{name}.{label}"), "numFields": fields, "numParams": parameters, "type": constructor_type})
        recursors = []
        if recursor:
            recursors.append({"all": [family], "isUnsafe": False, "k": False, "levelParams": self.parameters(levels), "name": self.name(f"{name}.rec"), "numIndices": indices, "numMinors": len(constructors), "numMotives": 1, "numParams": parameters, "rules": [], "type": recursor})
        self.raw({"inductive": {"ctors": records, "recs": recursors, "types": [{"all": [family], "ctors": [record["name"] for record in records], "isRec": recursive, "isReflexive": False, "isUnsafe": False, "levelParams": self.parameters(levels), "name": family, "numIndices": indices, "numNested": 0, "numParams": parameters, "type": kind}]}})


class Suite:
    def __init__(self, kernel):
        self.kernel, self.failures, self.count = kernel, [], 0

    def run(self, *texts):
        with tempfile.TemporaryDirectory() as folder:
            paths = []
            for position, text in enumerate(texts):
                path = pathlib.Path(folder) / f"case{position}.ndjson"
                path.write_bytes(text if isinstance(text, bytes) else text.encode())
                paths.append(str(path))
            done = subprocess.run([self.kernel, "--fuel", "2000000", *paths], capture_output=True, timeout=600)
        accepted = done.returncode == 0 and b"Verification is COMPLETE" in done.stdout
        return accepted, done.returncode, done.stderr.decode(errors="replace").strip()

    def expect(self, label, export, message=None, challenge=()):
        texts = ["\n".join(entry.lines) + "\n" if isinstance(entry, Export) else entry for entry in (export, *challenge)]
        accepted, status, output = self.run(*texts)
        self.count += 1
        if message is None and not accepted:
            self.failures.append(f"{label}: valid export rejected: {output}")
        if message is not None and (accepted or status not in (1, 2) or message not in output):
            self.failures.append(f"{label}: expected rejection '{message}', got status {status}: {output or 'accepted'}")


def evaluate(term, values):
    if isinstance(term, int):
        return term
    if isinstance(term, str):
        return values[term]
    if term[0] == "succ":
        return evaluate(term[1], values) + 1
    left, right = evaluate(term[1], values), evaluate(term[2], values)
    if term[0] == "imax" and right == 0:
        return 0
    return max(left, right)


def random_level(source, depth):
    if depth == 0 or source.random() < 0.2:
        return source.choice([0, 1, 2, "u", "v", "w"])
    if source.random() < 0.3:
        return ("succ", random_level(source, depth - 1))
    return (source.choice(["max", "imax"]), random_level(source, depth - 1), random_level(source, depth - 1))


def rewrite_level(source, term):
    if not isinstance(term, tuple):
        return term
    parts = tuple(rewrite_level(source, part) for part in term[1:])
    if term[0] == "max" and source.random() < 0.5:
        return ("max", parts[1], parts[0])
    if term[0] == "imax" and isinstance(parts[1], tuple) and parts[1][0] == "max" and source.random() < 0.6:
        return ("max", ("imax", parts[0], parts[1][1]), ("imax", parts[0], parts[1][2]))
    if term[0] == "imax" and source.random() < 0.4:
        return ("max", parts[1], ("imax", parts[0], parts[1]))
    if term[0] == "succ" and isinstance(parts[0], tuple) and parts[0][0] == "max":
        return ("max", ("succ", parts[0][1]), ("succ", parts[0][2]))
    return (term[0], *parts)


def check_empty_text(suite):
    case = Export("string-literals.ndjson")
    text = case.constant("String")
    letters = case.apply(case.constant("List.nil", 0), case.constant("Char"))
    empty = case.apply(case.constant("String.ofList"), letters)
    literal = case.node({"strVal": ""})
    equation = case.apply(case.constant("Eq", 1), text, literal, empty)
    case.theorem("emptyText", equation, case.apply(case.constant("Eq.refl", 1), text, literal))
    suite.expect("empty text without Char.ofNat", case)


def expect_levels(suite, left, right, same):
    export = Export()
    export.definition("sample", export.sort(("succ", left)), export.sort(right), levels="uvw")
    suite.expect(f"levels {left} and {right}", export, None if same else "declaration type mismatch")


def check_nested_levels(suite):
    wide = ("max", ("imax", ("succ", "u"), ("max", "u", "v")), 1)
    expect_levels(suite, ("max", ("succ", "u"), "v"), wide, True)
    expect_levels(suite, wide, ("max", ("succ", "u"), "v"), True)
    expect_levels(suite, wide, ("max", ("succ", "u"), ("succ", "v")), False)
    deep = ("max", ("imax", "u", ("imax", "v", ("max", "u", "w"))), 1)
    expect_levels(suite, deep, ("max", ("max", ("imax", "u", "w"), "u"), ("max", ("imax", "v", ("max", "u", "w")), 1)), True)


def check_levels(suite, count):
    source = random.Random(20260101)
    assignments = [dict(zip("uvw", values)) for values in itertools.product(range(7), repeat=3)]
    equal = 0
    for number in range(count):
        left = random_level(source, 4)
        right = rewrite_level(source, left) if number % 2 else random_level(source, 3)
        same = all(evaluate(left, values) == evaluate(right, values) for values in assignments)
        equal += same
        expect_levels(suite, left, right, same)
    if not count // 5 < equal < count - count // 5:
        suite.failures.append(f"universe samples are not balanced: {equal} of {count}")


OPERATIONS = {
    "add": lambda a, b: a + b,
    "sub": lambda a, b: max(0, a - b),
    "mul": lambda a, b: a * b,
    "div": lambda a, b: a // b if b else 0,
    "mod": lambda a, b: a % b if b else a,
    "gcd": lambda a, b: math.gcd(a, b),
    "pow": lambda a, b: a ** b,
    "shiftLeft": lambda a, b: a << b,
    "shiftRight": lambda a, b: a >> b,
}


def random_natural(source):
    shape = source.randrange(6)
    if shape == 0:
        return source.choice([0, 1, 2, 3])
    bits = source.choice([5, 29, 30, 31, 59, 60, 61, 90, 120, 300, 1000])
    if shape == 1:
        return max(0, (1 << bits) + source.choice([-1, 0, 1]))
    if shape == 2:
        return ((1 << bits) - 1) << source.choice([0, 30, 60, 90])
    return source.getrandbits(bits)


def check_naturals(suite, count):
    source = random.Random(20260102)
    export = Export("natural-certificates.ndjson")
    wrong = []
    natural = export.constant("Nat")
    boolean = export.constant("Bool")
    for number in range(count):
        for name, model in OPERATIONS.items():
            left, right = random_natural(source), random_natural(source)
            if name in ("pow", "shiftLeft", "shiftRight"):
                right = source.randrange(200)
            if name == "pow":
                left = left >> 100 if left.bit_length() > 200 else left
            if name in ("div", "mod", "gcd") and source.random() < 0.4:
                left = right * source.getrandbits(80) + source.choice([0, 1, max(0, right - 1)])
            value = model(left, right)
            term = export.apply(export.constant(f"Nat.{name}"), export.natural(left), export.natural(right))
            equation = export.apply(export.constant("Eq", 1), natural, term, export.natural(value))
            proof = export.apply(export.constant("Eq.refl", 1), natural, export.natural(value))
            export.theorem(f"sample.{name}{number}", equation, proof)
            if number % 25 == 0:
                bad = value + source.choice([1, 1 << 30, 1 << 60])
                wrong.append((f"{name} {left} {right} is not {bad}", name, left, right, bad))
        for name, model in (("beq", lambda a, b: a == b), ("ble", lambda a, b: a <= b)):
            left = random_natural(source)
            right = source.choice([left, left + 1, max(0, left - 1), random_natural(source)])
            value = export.constant("Bool.true" if model(left, right) else "Bool.false")
            term = export.apply(export.constant(f"Nat.{name}"), export.natural(left), export.natural(right))
            equation = export.apply(export.constant("Eq", 1), boolean, term, value)
            export.theorem(f"sample.{name}{number}", equation, export.apply(export.constant("Eq.refl", 1), boolean, value))
    suite.expect(f"{count * 11} natural results", export)
    for label, name, left, right, bad in wrong:
        export = Export("natural-certificates.ndjson")
        natural = export.constant("Nat")
        term = export.apply(export.constant(f"Nat.{name}"), export.natural(left), export.natural(right))
        equation = export.apply(export.constant("Eq", 1), natural, term, export.natural(bad))
        export.theorem("sample.wrong", equation, export.apply(export.constant("Eq.refl", 1), natural, export.natural(bad)))
        suite.expect(label, export, "declaration type mismatch")


def check_declarations(suite):
    export = Export()
    proposition, kind = export.sort(0), export.sort(1)
    falsity = export.arrow(proposition, export.variable(0))
    truth = export.arrow(proposition, export.arrow(export.variable(0), export.variable(1)))
    proof = export.function(proposition, export.function(export.variable(0), export.variable(0)))
    start = list(export.lines)

    def fresh():
        copy = Export()
        copy.__dict__.update({key: (value.copy() if hasattr(value, "copy") else value) for key, value in export.__dict__.items()})
        copy.lines = list(start)
        return copy

    case = fresh()
    case.theorem("identity", truth, proof)
    suite.expect("valid theorem", case)
    valid = "\n".join(case.lines) + "\n"
    case = fresh()
    case.theorem("bad", falsity, proof)
    suite.expect("proof of another statement", case, "declaration type mismatch")
    case = fresh()
    case.theorem("bad", falsity, case.constant("bad"))
    suite.expect("theorem proves itself", case, "unknown constant")
    case = fresh()
    first, second = case.constant("first"), case.constant("second")
    case.theorem("first", falsity, second)
    case.theorem("second", falsity, first)
    suite.expect("circular theorems", case, "unknown constant")
    case = fresh()
    case.definition("loop", falsity, case.constant("loop"))
    suite.expect("definition uses itself", case, "unknown constant")
    case = fresh()
    case.opaque("loop", falsity, case.constant("loop"))
    suite.expect("opaque value uses itself", case, "unknown constant")
    case = fresh()
    case.opaque("bad", falsity, proof)
    suite.expect("opaque value has another type", case, "declaration type mismatch")
    case = fresh()
    case.theorem("data", kind, proposition)
    suite.expect("theorem is not a proposition", case, "theorem type is not a proposition")
    case = fresh()
    case.theorem("identity", truth, proof)
    case.theorem("identity", truth, proof)
    suite.expect("repeated name", case, "repeated declaration")
    case = fresh()
    case.axiom("inconsistent", falsity)
    suite.expect("new axiom", case, "disallowed axiom")
    case = fresh()
    case.axiom("sorryAx", falsity)
    suite.expect("sorry axiom", case, "disallowed axiom")
    for name in ("propext", "Classical.choice", "Quot.sound"):
        case = fresh()
        case.axiom(name, falsity)
        suite.expect(f"{name} without its dependencies", case, "required constant is missing" if name == "propext" else "wrong primitive universes")
    case = fresh()
    case.definition("sample", case.sort(("succ", "u")), case.sort("u"))
    suite.expect("undeclared universe", case, "unbound universe parameter")
    case = fresh()
    case.definition("sample", case.sort(("succ", "u")), case.sort("u"), levels="uu")
    suite.expect("repeated universe", case, "repeated universe parameter")
    case = fresh()
    case.definition("sample", kind, proposition, levels="u")
    case.definition("use", kind, case.constant("sample"))
    suite.expect("missing universe argument", case, "wrong universe count")
    case = fresh()
    case.definition("sample", kind, proposition, levels="u")
    case.definition("use", kind, case.constant("sample", 0, 0))
    suite.expect("extra universe argument", case, "wrong universe count")
    case = fresh()
    case.definition("sample", kind, kind)
    suite.expect("Type in Type", case, "declaration type mismatch")
    case = fresh()
    case.definition("sample", kind, case.variable(0))
    suite.expect("loose variable", case, "unbound variable")
    case = fresh()
    case.definition("sample", kind, case.apply(proposition, proposition))
    suite.expect("application of a sort", case, "application of a non-function")
    case = fresh()
    case.definition("sample", kind, case.natural(3))
    suite.expect("literal without Nat", case, "required constant is missing")
    case = fresh()
    case.definition("Nat", kind, truth)
    case.definition("sample", case.constant("Nat"), case.natural(3))
    suite.expect("literal with a defined Nat", case, "reserved name has another kind")
    case = fresh()
    case.definition("sample", kind, truth, safety="unsafe")
    suite.expect("unsafe definition", case, "not canonical")
    case = fresh()
    case.definition("sample", kind, truth, safety="partial")
    suite.expect("partial definition", case, "not canonical")
    case = fresh()
    case.opaque("sample", truth, proof, isUnsafe=True)
    suite.expect("unsafe opaque value", case, "not canonical")
    case = fresh()
    case.theorem("identity", truth, proof)
    case.raw(case.lines[-1].replace("identity", "other").replace('"all":[', '"all":[1,'))
    suite.expect("definition group with two names", case, "unsupported mutual definition")
    suite.expect("empty file line", valid + "\n", "")
    suite.expect("trailing text", valid + "{}\n", "unsupported record")
    suite.expect("truncated record", valid[:-9], "")
    for label, record, message in (
        ("natural literal", '{"ie":1,"natVal":"12', "not canonical"),
        ("text", '{"in":2,"str":{"pre":0,"str":"abc', "unterminated text"),
        ("escape", '{"in":2,"str":{"pre":0,"str":"abc\\', "invalid escape"),
        ("hexadecimal escape", '{"in":2,"str":{"pre":0,"str":"\\u12', "invalid escape"),
        ("surrogate", '{"in":2,"str":{"pre":0,"str":"\\uD800\\', "invalid surrogate"),
    ):
        suite.expect(f"truncated {label}", "\n".join([META, '{"in":1,"str":{"pre":0,"str":"a"}}', '{"ie":0,"sort":0}', record]), message)
    suite.expect("truncated header", META[:57], "unterminated text")
    suite.expect("spaces in a record", valid.replace('"thm":{', '"thm": {'), "unsupported record")
    suite.expect("carriage return", valid.replace("\n", "\r\n"), "")
    suite.expect("invalid text encoding", valid.encode().replace(b"identity", b"identit\xff"), "invalid text encoding")
    suite.expect("overlong text encoding", valid.encode().replace(b"identity", b"identi\xc0\xaf"), "invalid text encoding")
    suite.expect("leading zero", valid.replace('"bvar":0', '"bvar":00'), "leading zero")
    suite.expect("negative index", valid.replace('"bvar":0', '"bvar":-1'), "bounded number")
    suite.expect("huge variable index", valid.replace('"bvar":0', '"bvar":99999'), "")


def check_inductives(suite):
    export = Export()
    kind, proposition = export.sort(1), export.sort(0)
    text = export.apply(export.function(kind, kind), export.constant("T"))
    export.inductive("T", text, [], recursor=export.arrow(export.arrow(export.constant("T"), proposition), export.arrow(export.constant("T"), export.apply(export.variable(1), export.variable(0)))))
    suite.expect("inductive type refers to itself", export, "unknown constant")
    export = Export()
    kind, proposition = export.sort(1), export.sort(0)
    self = export.constant("T")
    export.inductive("T", kind, [("mk", 1, export.arrow(export.arrow(self, proposition), self))], recursive=True)
    suite.expect("negative occurrence", export, "non-positive occurrence")
    export = Export()
    kind, proposition = export.sort(1), export.sort(0)
    self = export.constant("T")
    export.inductive("T", kind, [("mk", 1, export.arrow(export.arrow(export.arrow(self, proposition), proposition), self))], recursive=True)
    suite.expect("double negative occurrence", export, "non-positive occurrence")
    export = Export()
    kind = export.sort(1)
    self = export.constant("T")
    export.inductive("T", kind, [("mk", 1, export.arrow(kind, self))])
    suite.expect("field universe is too large", export, "constructor field universe is too large")
    export = Export()
    kind, proposition = export.sort(1), export.sort(0)
    self = export.constant("T")
    export.inductive("T", kind, [("mk", 0, proposition)])
    suite.expect("constructor of another type", export, "invalid constructor result")
    export = Export()
    kind = export.sort(1)
    export.inductive("T", kind, [("mk", 0, export.constant("T"))], levels="u")
    suite.expect("constructor with missing universes", export, "wrong universe count")
    export = Export()
    kind, proposition = export.sort(1), export.sort(0)
    export.definition("Wrap", export.arrow(kind, kind), export.function(kind, export.arrow(export.variable(0), proposition)))
    self = export.constant("T")
    export.inductive("T", kind, [("mk", 1, export.arrow(export.apply(export.constant("Wrap"), self), self))], recursive=True)
    suite.expect("negative occurrence behind a definition", export, "non-positive occurrence")
    export = Export()
    kind = export.sort(1)
    self = export.constant("T")
    export.inductive("T", kind, [("mk", 0, self)], recursor=export.arrow(kind, kind))
    suite.expect("forged recursor", export, "recursor")
    export = Export()
    kind, proposition = export.sort(1), export.sort(0)
    family = export.arrow(kind, kind)
    applied = export.apply(export.constant("T"), export.apply(export.constant("T"), export.variable(0)))
    export.inductive("T", family, [("mk", 1, export.arrow(kind, export.arrow(applied, export.apply(export.constant("T"), export.variable(1)))))], parameters=1, recursive=True)
    suite.expect("occurrence in its own parameter", export, "")
    export = Export("proof-proj-existsIdentity.ndjson")
    names = {text: position for position, text in export.texts.items()}
    pair = next((text for text in names if text.endswith("Exists") and "." not in text), None)
    if pair is None:
        suite.failures.append("the projection fixture has no Exists family")
        return
    level = "u"
    carrier = export.sort(level)
    predicate = export.arrow(export.variable(0), export.sort(0))
    witness = export.apply(export.constant(pair, level), export.variable(1), export.variable(0))
    statement = export.arrow(carrier, export.arrow(predicate, export.arrow(witness, export.variable(2))))
    value = export.function(carrier, export.function(predicate, export.function(witness, export.projection(pair, 0, export.variable(0)))))
    export.definition("extract", statement, value, levels="u")
    suite.expect("data projection from a proposition", export, "data projection from a proposition")


def before(target):
    source = Export("natural-certificates.ndjson")
    name = next(position for position, text in source.texts.items() if text == target)
    case = Export()
    for line in source.lines[1:]:
        record = json.loads(line)
        body = record.get("def") or record.get("thm") or {}
        if body.get("name") == name:
            return case
        case.lines.append(line)
        case.absorb(record)
    raise SystemExit(f"{target} is not in the fixture")


def axiom_export(fixture, change):
    lines = (ROOT / "fixtures" / fixture).read_text(encoding="utf-8").splitlines()
    position = next(index for index, line in enumerate(lines) if line.startswith('{"axiom"'))
    export = Export()
    export.lines = lines[:position]
    for line in lines[1:position]:
        export.absorb(json.loads(line))
    record = json.loads(lines[position])
    change(export, record["axiom"])
    export.raw(record)
    return export


def set_false(export, axiom):
    proposition = export.sort(0)
    axiom["type"] = export.arrow(proposition, export.variable(0))


def add_premise(export, axiom):
    axiom["type"] = export.arrow(export.sort(0), axiom["type"])


def add_universe(export, axiom):
    axiom["levelParams"] = [*axiom["levelParams"], export.name("extra")]


def check_axioms(suite):
    for name, fixture in (("propext", "audit-usePropext.ndjson"), ("Classical.choice", "audit-choiceWitness.ndjson"), ("Quot.sound", "audit-quotientSound.ndjson")):
        suite.expect(f"{name} with its exact type", axiom_export(fixture, lambda export, axiom: None))
        suite.expect(f"{name} states False", axiom_export(fixture, set_false), "wrong primitive signature")
        suite.expect(f"{name} with one more premise", axiom_export(fixture, add_premise), "wrong primitive signature")
        suite.expect(f"{name} with one more universe", axiom_export(fixture, add_universe), "universe")


def check_heights(suite):
    for height in (0, 4294967293, 4294967294, 4294967295):
        export = Export()
        export.definition("sample", export.sort(1), export.sort(0), hints={"regular": height})
        suite.expect(f"definition height {height}", export)
    for height in (4294967296, 999999999999999999):
        export = Export()
        export.definition("sample", export.sort(1), export.sort(0), hints={"regular": height})
        suite.expect(f"definition height {height}", export, "definition height is too large")


def check_primitives(suite):
    for target in ("add", "mul", "sub", "pow", "shiftLeft", "shiftRight"):
        case = before(f"Nat.{target}")
        natural = case.constant("Nat")
        value = case.function(natural, case.function(natural, case.natural(7)))
        case.definition(f"Nat.{target}", case.arrow(natural, case.arrow(natural, natural)), value)
        suite.expect(f"changed Nat.{target}", case, "natural operation does not satisfy its equation")
    for target in ("beq", "ble"):
        case = before(f"Nat.{target}")
        natural, boolean = case.constant("Nat"), case.constant("Bool")
        value = case.function(natural, case.function(natural, case.constant("Bool.true")))
        case.definition(f"Nat.{target}", case.arrow(natural, case.arrow(natural, boolean)), value)
        suite.expect(f"changed Nat.{target}", case, "natural operation does not satisfy its equation")
    for target in ("mod_lt", "mod_add_div", "div_zero", "gcd_zero_left", "gcd_rec"):
        case = before(f"Nat.{target}")
        proposition = case.sort(0)
        statement = case.arrow(proposition, case.arrow(case.variable(0), case.variable(1)))
        case.theorem(f"Nat.{target}", statement, case.function(proposition, case.function(case.variable(0), case.variable(0))))
        suite.expect(f"Nat.{target} with another statement", case, "wrong natural certificate")


TARGETS = ("riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re", "LFunction_eq_zero_re", "LFunction_eq_zero_re_of_isPrimitive")


def statement_export(targets, statement="identity", declared=True):
    export = Export()
    proposition = export.sort(0)
    identity = export.arrow(proposition, export.arrow(export.variable(0), export.variable(1)))
    choices = {"identity": identity, "constant": export.arrow(proposition, export.arrow(proposition, export.arrow(export.variable(1), export.variable(2))))}
    proofs = {
        "identity": export.function(proposition, export.function(export.variable(0), export.variable(0))),
        "constant": export.function(proposition, export.function(proposition, export.function(export.variable(1), export.variable(0)))),
    }
    if declared:
        export.definition("Statement", proposition, choices[statement])
    for target in targets:
        export.theorem(target, export.constant("Statement"), proofs[statement])
    return export


def change_group(source, change):
    lines = source.splitlines()
    position = next(index for index, line in enumerate(lines) if line.startswith('{"inductive"'))
    group = json.loads(lines[position])
    names = [json.loads(line)["in"] for line in lines[1:position] if '"in":' in line]
    change(group["inductive"], names[-1])
    lines[position] = dump(group)
    return "\n".join(lines) + "\n"


def extend_group(body, name):
    for entry in body["types"] + body["recs"]:
        entry["all"].append(name)


def literal_export(omitted=""):
    source = Export("string-literals.ndjson")
    export = Export()
    for line in source.lines[1:]:
        record = json.loads(line)
        body = record.get("def") or record.get("thm") or {}
        if "thm" in record or source.texts.get(body.get("name")) == omitted:
            continue
        export.lines.append(line)
        export.absorb(record)
    return export


def add_targets(export):
    proposition = export.sort(0)
    export.definition("Statement", proposition, export.arrow(proposition, export.arrow(export.variable(0), export.variable(1))))
    proof = export.function(proposition, export.function(export.variable(0), export.variable(0)))
    for target in TARGETS:
        export.theorem(target, export.constant("Statement"), proof)
    return export


def check_literals(suite):
    message = "challenge uses a constant that it does not declare"
    solution = add_targets(literal_export())
    suite.expect("challenge with a text and its constants", solution, challenge=[add_targets(literal_export())])
    suite.expect("challenge with a text and no String.ofList", solution, message, [add_targets(literal_export("String.ofList"))])
    numbers = add_targets(before("Nat.add"))
    count = statement_export(TARGETS)
    count.natural(5)
    suite.expect("challenge with a number and no Nat", numbers, message, [count])
    suite.expect("challenge with a number that the solution cannot have", statement_export(TARGETS), message, [count])
    text = statement_export(TARGETS)
    text.node({"strVal": "abc"})
    suite.expect("challenge with a text that the solution cannot have", statement_export(TARGETS), message, [text])
    larger = add_targets(literal_export())
    larger.name("Nat")
    suite.expect("challenge with a text and no Char.ofNat", larger, challenge=[add_targets(literal_export())])


def check_challenges(suite):
    solution = statement_export(TARGETS)
    suite.expect("equal challenge", solution, challenge=[statement_export(TARGETS)])
    suite.expect("challenge with another definition", solution, "challenge declaration differs", [statement_export(TARGETS, "constant")])
    suite.expect("challenge without a definition", solution, "challenge uses a constant that it does not declare", [statement_export(TARGETS, declared=False)])
    suite.expect("challenge with a repeated target", solution, "repeated challenge declaration", [statement_export([TARGETS[0]] * 5)])
    suite.expect("challenge without a target", solution, "challenge does not contain every target", [statement_export(TARGETS[:4])])
    suite.expect("solution without a target", statement_export(TARGETS[1:]), "challenge declaration is missing", [statement_export(TARGETS)])
    extra = statement_export(TARGETS)
    extra.axiom("assumed", extra.constant("Statement"))
    suite.expect("challenge with an extra axiom", solution, "challenge declaration is missing", [extra])
    suite.expect("solution with an extra axiom", extra, "disallowed axiom", [statement_export(TARGETS)])
    placeholder = statement_export(TARGETS)
    placeholder.axiom("sorryAx", placeholder.sort(0))
    placeholder.axiom("sorryAx", placeholder.sort(0))
    suite.expect("challenge with a repeated placeholder", solution, "repeated challenge declaration", [placeholder])
    unbound = statement_export(TARGETS[:4])
    unbound.theorem(TARGETS[4], unbound.constant("Statement"), unbound.variable(0))
    suite.expect("challenge with an open proof", solution, "unbound variable", [unbound])
    open_placeholder = statement_export(TARGETS)
    open_placeholder.axiom("sorryAx", open_placeholder.variable(0))
    suite.expect("challenge with an open placeholder", solution, "unbound variable", [open_placeholder])
    check_literals(suite)
    source = (ROOT / "fixtures/hidden-index.ndjson").read_text(encoding="utf-8")
    suite.expect("challenge without a recursor", source, "challenge inductive group differs", [change_group(source, lambda body, name: body["recs"].pop())])
    suite.expect("challenge with another group list", source, "inductive group list mismatch", [change_group(source, extend_group)])
    suite.expect("challenge with a family only", source, "challenge does not contain every target", [source])
    lines = source.splitlines()
    position = next(index for index, line in enumerate(lines) if line.startswith('{"inductive"') and len(json.loads(line)["inductive"]["ctors"]) > 0)
    group = json.loads(lines[position])
    group["inductive"]["ctors"].pop()
    lines[position] = dump(group)
    suite.expect("challenge without a constructor type", source, "challenge inductive group differs", ["\n".join(lines) + "\n"])


def move_constructor(source):
    lines = source.splitlines()
    first, second = (index for index, line in enumerate(lines) if line.startswith('{"inductive"'))
    groups = {index: json.loads(lines[index]) for index in (first, second)}
    groups[second]["inductive"]["ctors"].append(groups[first]["inductive"]["ctors"].pop())
    for index, group in groups.items():
        lines[index] = dump(group)
    return "\n".join(lines) + "\n"


def reverse_group(body):
    body["types"].reverse()
    for entry in body["types"] + body["recs"]:
        entry["all"].reverse()


def change_mutual(source):
    lines = source.splitlines()
    position = next(index for index, line in enumerate(lines) if line.startswith('{"inductive"') and len(json.loads(line)["inductive"]["types"]) > 1)
    group = json.loads(lines[position])
    reverse_group(group["inductive"])
    lines[position] = dump(group)
    return "\n".join(lines) + "\n"


def check_records(suite):
    source = (ROOT / "fixtures/family-two-proofs.ndjson").read_text(encoding="utf-8")
    suite.expect("genuine header and rules", source)
    suite.expect("comma after the last rule", source.replace('}],"type"', '},],"type"', 1), "export record is not canonical")
    suite.expect("challenge with a moved constructor", source, "challenge inductive group differs", [move_constructor(source)])
    mutual = (ROOT / "fixtures/family-nested-mutual-odd.ndjson").read_text(encoding="utf-8")
    suite.expect("challenge with another type order", mutual, "challenge inductive group differs", [change_mutual(mutual)])
    header, rest = source.split("\n", 1)
    for label, changed in {
        "header without an end": header[:-2],
        "header with more text": header + " ",
        "header with another field": header.replace('"lean":{', '"lean":{"other":1,'),
        "header with a control character": header.replace('"version":"3.1.0"},"format"', '"version":"3.1\t"},"format"'),
    }.items():
        suite.expect(label, f"{changed}\n{rest}", "(line 1, ")


def family_export(fixture, family, change):
    lines = (ROOT / "fixtures" / fixture).read_text(encoding="utf-8").splitlines()
    names = {json.loads(line)["in"]: json.loads(line)["str"]["str"] for line in lines[1:] if '"str":{"pre":0' in line}
    position = next(index for index, line in enumerate(lines) if line.startswith('{"inductive"') and names.get(json.loads(line)["inductive"]["types"][0]["name"]) == family)
    export = Export()
    export.lines = lines[:position]
    for line in lines[1:position]:
        export.absorb(json.loads(line))
    record = json.loads(lines[position])
    change(export, record["inductive"])
    export.raw(record)
    return export


def loop_rule(export, body):
    recursor = body["recs"][0]
    first, second = export.constant("TwoProofs.first"), export.constant("TwoProofs.second")
    motive = export.arrow(export.constant("TwoProofs"), export.sort(0))
    call = export.apply(export.constant("TwoProofs.rec"), export.variable(2), export.variable(1), export.variable(0), first)
    minors = export.function(export.apply(export.variable(0), first), export.function(export.apply(export.variable(1), second), call))
    recursor["rules"][0]["rhs"] = export.function(motive, minors)


def hide_major(export, body):
    recursor = body["recs"][0]
    family, first, second = (export.constant(name) for name in ("TwoProofs", "TwoProofs.first", "TwoProofs.second"))
    hidden = export.apply(export.function(export.sort(0), export.variable(0)), family)
    result = export.arrow(hidden, export.apply(export.variable(3), export.variable(0)))
    minors = export.arrow(export.apply(export.variable(0), first), export.arrow(export.apply(export.variable(1), second), result))
    recursor["type"] = export.arrow(export.arrow(family, export.sort(0)), minors)


def claim_constructor(export, body):
    name = export.name("Nat.zero")
    body["ctors"][0]["name"] = body["types"][0]["ctors"][0] = body["recs"][0]["rules"][0]["ctor"] = name


def forge_nested(export, body):
    body["types"][0].update(isRec=True, isReflexive=True, numNested=1)


def check_families(suite):
    keep = lambda export, body: None
    suite.expect("two proofs", family_export("family-two-proofs.ndjson", "TwoProofs", keep))
    suite.expect("rule that calls its recursor", family_export("family-two-proofs.ndjson", "TwoProofs", loop_rule), "recursor rule mismatch")
    suite.expect("recursor with a hidden major", family_export("family-two-proofs.ndjson", "TwoProofs", hide_major), "invalid recursor family")
    suite.expect("reserved constructor of another family", family_export("family-two-proofs.ndjson", "TwoProofs", claim_constructor), "reserved constructor of another family")
    suite.expect("dead occurrence as a nested family", family_export("family-hidden-data.ndjson", "HiddenData", forge_nested), "nested count mismatch")
    for fixture in ("hidden-sort", "hidden-data", "nested-mutual-odd", "nested-mutual-box", "nested-producer", "hidden-arrow"):
        suite.expect(fixture, (ROOT / f"fixtures/family-{fixture}.ndjson").read_text(encoding="utf-8"))


def check_group_scopes(suite):
    for label, message in (
        ("nested-inductive-inductive", "nested family index contains the family"),
        ("recursor-type-self", "unknown constant"),
    ):
        path = ROOT / "fixtures" / f"invalid-{label}.ndjson"
        suite.expect(label, path.read_text(encoding="utf-8"), message)


def mutual_order():
    export = before("Nat.mod_lt")
    kept = [line for line in export.lines if '"inductive"' in line]
    order = export.name("Nat.le")
    line = next(entry for entry in kept if f'"name":{order},' in entry)
    group = json.loads(line)
    dummy, maker = export.name("Dummy"), export.name("Dummy.mk")
    self = export.constant("Dummy")
    body = group["inductive"]
    body["ctors"].append({"cidx": 0, "induct": dummy, "isUnsafe": False, "levelParams": [], "name": maker, "numFields": 0, "numParams": 1, "type": self})
    family = dict(body["types"][0], name=dummy, ctors=[maker], numIndices=0, type=export.sort(1))
    body["types"].insert(0, family)
    for entry in body["types"] + body["recs"]:
        entry["all"] = [dummy, order]
    position = export.lines.index(line)
    late = [entry for entry in export.lines[position + 1:] if '"in":' in entry or '"il":' in entry or '"ie":' in entry]
    export.lines = export.lines[:position] + late + [dump(group)]
    return export


def check_primitive_shapes(suite):
    for label, message in (
        ("fake-quot-false", "reserved name has another kind"),
        ("fake-quot-ind-false", "reserved name has another kind"),
        ("fake-quot-sound-false", "reserved name has another kind"),
        ("mutual-nat-false", "primitive family is in a mutual group"),
        ("mutual-iff-false", "primitive family is in a mutual group"),
    ):
        path = ROOT / "fixtures" / f"unsound-{label}.ndjson"
        suite.expect(label, path.read_text(encoding="utf-8"), message)
    suite.expect("Nat.le in a mutual group", mutual_order(), "primitive family is in a mutual group")
    for name, message in (("Bool.true", "reserved name has another kind"), ("Nat.zero", "reserved name has another kind")):
        export = Export()
        kind, proposition = export.sort(1), export.sort(0)
        truth = export.arrow(proposition, export.arrow(export.variable(0), export.variable(1)))
        export.raw({"opaque": {"all": [export.name(name)], "isUnsafe": False, "levelParams": export.parameters("u"), "name": export.name(name), "type": kind, "value": truth}})
        first, second = export.constant(name, 0), export.constant(name, 1)
        export.definition("same", export.arrow(first, second), export.function(first, export.variable(0)))
        suite.expect(f"opaque {name} with two universes", export, message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True)
    parser.add_argument("--levels", type=int, default=1500)
    parser.add_argument("--naturals", type=int, default=300)
    options = parser.parse_args()
    sys.set_int_max_str_digits(0)
    suite = Suite(options.kernel)
    check_declarations(suite)
    check_inductives(suite)
    check_primitives(suite)
    check_primitive_shapes(suite)
    check_axioms(suite)
    check_heights(suite)
    check_challenges(suite)
    check_records(suite)
    check_group_scopes(suite)
    check_families(suite)
    check_nested_levels(suite)
    check_empty_text(suite)
    check_naturals(suite, options.naturals)
    check_levels(suite, options.levels)
    for failure in suite.failures:
        print(f"FAIL {failure}")
    print(f"{suite.count - len(suite.failures)} of {suite.count} cases passed")
    return 1 if suite.failures else 0


if __name__ == "__main__":
    sys.exit(main())
