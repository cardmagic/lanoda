#!/usr/bin/env python3
"""Mutate genuine Lean exports and compare the kernel with a reference checker.

Each mutant changes one field of one record. The kernel must never accept a
mutant that the second reference rejects. The reference verdicts are only test
oracles. The kernel does not read them.
"""
import argparse
import collections
import concurrent.futures
import json
import pathlib
import random
import subprocess
import sys
import tempfile

PERMITTED = ["propext", "Classical.choice", "Quot.sound"]


def dump(record):
    return json.dumps(record, separators=(",", ":"), sort_keys=True, ensure_ascii=False)


def near(random_source, value, limit):
    if limit <= 1:
        return None
    if random_source.random() < 0.7:
        candidate = value + random_source.choice([-3, -2, -1, 1, 2, 3])
    else:
        candidate = random_source.randrange(limit)
    return candidate if 0 <= candidate < limit and candidate != value else None


def numeric_places(node, path=()):
    if isinstance(node, dict):
        for key, value in node.items():
            yield from numeric_places(value, path + (key,))
    elif isinstance(node, list):
        for index, value in enumerate(node):
            yield from numeric_places(value, path + (index,))
    elif isinstance(node, bool):
        yield path, node
    elif isinstance(node, int):
        yield path, node


def mutate(random_source, lines):
    for _ in range(1000):
        position = random_source.randrange(1, len(lines))
        if random_source.random() < 0.6:
            candidates = [index for index in range(max(1, position - 400), min(len(lines), position + 400)) if lines[index][2:5] in ("thm", "def", "ind", "opa", "quo", "axi")]
            if candidates:
                position = random_source.choice(candidates)
        record = json.loads(lines[position])
        index_key = next((key for key in ("in", "il", "ie") if key in record), None)
        body = {key: value for key, value in record.items() if key != index_key}
        places = [(path, value) for path, value in numeric_places(body) if path[-1] != "hints" and "hints" not in path]
        if not places:
            continue
        path, value = random_source.choice(places)
        limit = record[index_key] if index_key == "ie" else 1 << 30
        changed = (not value) if isinstance(value, bool) else near(random_source, value, limit)
        if changed is None:
            continue
        target = record
        for step in path[:-1]:
            target = target[step]
        target[path[-1]] = changed
        output = list(lines)
        output[position] = dump(record)
        return output, position + 1, ".".join(map(str, path)), value, changed
    raise SystemExit("no mutation place found")


def run_kernel(kernel, path):
    done = subprocess.run([kernel, "--fuel", "3000000", str(path)], capture_output=True, timeout=300)
    accepted = done.returncode == 0 and b"Verification is COMPLETE" in done.stdout
    return accepted, (done.stderr.decode(errors="replace").strip().splitlines() or [""])[0], done.returncode


def run_reference(reference, path):
    config = path.with_suffix(".json")
    config.write_text(json.dumps({"export_file_path": str(path), "use_stdin": False, "permitted_axioms": PERMITTED, "unpermitted_axiom_hard_error": True, "unsafe_permit_all_axioms": False, "nat_extension": True, "string_extension": True, "pp_to_stdout": False, "print_success_message": True}))
    try:
        done = subprocess.run([reference, str(config)], capture_output=True, timeout=300)
    except subprocess.TimeoutExpired:
        return None
    return done.returncode == 0


def run_second(second, path):
    try:
        done = subprocess.run([second, str(path)], capture_output=True, timeout=300)
    except subprocess.TimeoutExpired:
        return False
    return done.returncode == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True)
    parser.add_argument("--reference", required=True)
    parser.add_argument("--second", required=True, help="second reference that checks each accepted mutant")
    parser.add_argument("--count", type=int, default=200)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--keep", type=pathlib.Path)
    parser.add_argument("exports", nargs="+", type=pathlib.Path)
    options = parser.parse_args()
    sources = {path: path.read_text(encoding="utf-8").split("\n") for path in options.exports}
    for path, lines in sources.items():
        if lines[-1] == "":
            lines.pop()
        if not run_kernel(options.kernel, path)[0]:
            raise SystemExit(f"{path}: the kernel rejects the original export")
        if not run_second(options.second, path):
            raise SystemExit(f"{path}: the second reference rejects the original export")
    tally, reasons, unsound = collections.Counter(), collections.Counter(), []

    def attempt(number):
        random_source = random.Random(f"{options.seed}/{number}")
        source = options.exports[number % len(options.exports)]
        lines, line, field, before, after = mutate(random_source, sources[source])
        with tempfile.TemporaryDirectory() as folder:
            path = pathlib.Path(folder) / "mutant.ndjson"
            path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            accepted, reason, status = run_kernel(options.kernel, path)
            reference = run_reference(options.reference, path)
            confirmed = not accepted or run_second(options.second, path)
            label = f"{source.name} line {line} {field}: {before} -> {after}"
            if options.keep and not confirmed:
                options.keep.mkdir(parents=True, exist_ok=True)
                (options.keep / f"mutant-{options.seed}-{number}.ndjson").write_bytes(path.read_bytes())
            return accepted, reference, reason, status, label, confirmed

    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        for accepted, reference, reason, status, label, confirmed in pool.map(attempt, range(options.count)):
            tally[(accepted, reference)] += 1
            if not accepted:
                reasons[reason.split(" (")[0]] += 1
            if not confirmed:
                unsound.append(label)
            if status not in (0, 1, 2):
                unsound.append(f"{label}: abnormal status {status}")
            if not accepted and reference:
                print(f"stricter than the reference: {label}: {reason}")
    for (accepted, reference), count in sorted(tally.items(), key=str):
        print(f"kernel {'accepts' if accepted else 'rejects'}, reference {({True: 'accepts', False: 'rejects', None: 'has no verdict'})[reference]}: {count}")
    for reason, count in reasons.most_common():
        print(f"  {count:5} {reason}")
    for label in unsound:
        print(f"REVIEW: {label}")
    return 1 if unsound else 0


if __name__ == "__main__":
    sys.exit(main())
