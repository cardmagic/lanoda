#!/usr/bin/env python3
"""Compare the compiled kernel with the same source in the Lucash interpreter.

An accepted export must give identical output. A rejected export must give an
identical first message. The interpreter stops at the first rejection.
"""
import argparse
import concurrent.futures
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def run(command):
    done = subprocess.run([str(part) for part in command], capture_output=True, timeout=3600)
    messages = [line for line in done.stderr.decode(errors="replace").splitlines() if line.startswith("lanoda:")]
    return done.returncode, done.stdout.decode(errors="replace"), messages[:1]


def compare(kernel, path):
    compiled = run([kernel, path])
    interpreted = run([ROOT / "scripts/interpret-kernel.sh", path])
    if compiled[0] == 0 or interpreted[0] == 0:
        return compiled == interpreted, compiled, interpreted
    return compiled[0] == interpreted[0] and compiled[2] == interpreted[2] and bool(compiled[2]), compiled, interpreted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", required=True)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("exports", nargs="+", type=pathlib.Path)
    options = parser.parse_args()
    accepted = rejected = different = 0
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        for path, outcome in zip(options.exports, pool.map(lambda item: compare(options.kernel, item), options.exports)):
            same, compiled, interpreted = outcome
            if not same:
                different += 1
                print(f"DIFFERENT {path}: compiled {compiled[0]} {compiled[2]}, interpreted {interpreted[0]} {interpreted[2]}")
            elif compiled[0] == 0:
                accepted += 1
            else:
                rejected += 1
    print(f"{accepted} accepted identically, {rejected} rejected identically, {different} different")
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())
