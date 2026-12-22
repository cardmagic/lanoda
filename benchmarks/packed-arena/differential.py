#!/usr/bin/env python3
"""Compare the experimental arena with real Lucash structural operations.

Not proof verification. Refuses inputs over 8 MiB because the reference
checker retains the whole export in shell arrays. Metadata and lift traces
must match byte-for-byte; no prototype data is passed to the real verifier.
"""
import argparse
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def capture(command):
    start = time.monotonic()
    result = subprocess.run(command, cwd=ROOT, capture_output=True, timeout=300, check=True)
    return result.stdout, round(time.monotonic() - start, 6)


def compare(left, right, title):
    if left != right:
        a, b = left.splitlines(), right.splitlines()
        index = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{title} differs at row {index + 1} ({len(a)} vs {len(b)} rows)")


def select_queries(path, metadata, count):
    depths = [int(line.split(b"\t")[0]) for line in metadata.splitlines()]
    heights, tags = [], []
    fields = {"app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
              "letE": ("type", "body", "value"), "proj": ("struct",)}
    with path.open(encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            if "ie" not in row:
                continue
            tag = next(k for k in row if k != "ie")
            value = row[tag]
            heights.append(1 + max((heights[value[f]] for f in fields.get(tag, ())), default=0))
            tags.append(tag)
    assert len(depths) == len(heights), "incomplete metadata"
    choices = [i for i, (depth, h, tag) in enumerate(zip(depths, heights, tags))
               if depth > 0 and h < 30 and tag in fields]
    generator = random.Random(42)
    indices = generator.sample(choices, min(count, len(choices)))
    queries = [(i, generator.randrange(depths[i]), generator.randrange(1, 5)) for i in indices]
    queries.extend(queries[:count // 2])
    return queries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--binary", type=Path, default=HERE / "target/release/lanoda-arena-prototype")
    parser.add_argument("--lucash", default="lucash")
    parser.add_argument("--queries", type=int, default=1000, help="unique lift queries, then up to half repeated")
    args = parser.parse_args()
    path = args.input.resolve()
    if path.stat().st_size > 8 * 1024 * 1024 or not 1 <= args.queries <= 1000:
        parser.error("input must be <=8 MiB and queries must be between 1 and 1000")
    native = [str(args.binary.resolve())]
    shell = [args.lucash, str(HERE / "reference.lsh")]
    shell_metadata, shell_metadata_time = capture(shell + ["metadata", str(path)])
    native_metadata, native_metadata_time = capture(native + ["metadata", str(path)])
    compare(native_metadata, shell_metadata, "metadata")
    queries = select_queries(path, shell_metadata, args.queries)
    if not queries:
        raise ValueError("no eligible open composite expressions in input")
    with tempfile.TemporaryDirectory(prefix="lanoda-arena-bench-") as directory:
        query_path = Path(directory) / "queries.txt"
        query_path.write_text("".join(f"{i} {c} {n}\n" for i, c, n in queries))
        shell_lift, shell_lift_time = capture(shell + ["lift", str(path), str(query_path)])
        native_lift, native_lift_time = capture(native + ["lift", str(path), str(query_path)])
        compare(native_lift, shell_lift, "lift")
    print(json.dumps({"scope": "structural prototype only; not a proof verdict", "input_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                      "metadata_rows": len(shell_metadata.splitlines()), "metadata_sha256": hashlib.sha256(shell_metadata).hexdigest(),
                      "queries": len(queries), "generated_nodes": len(shell_lift.splitlines()) - len(queries),
                      "lift_sha256": hashlib.sha256(shell_lift).hexdigest(),
                      "elapsed_seconds": {"lucash_metadata": shell_metadata_time, "native_metadata": native_metadata_time,
                                          "lucash_lift": shell_lift_time, "native_lift": native_lift_time}}, indent=2))


if __name__ == "__main__":
    main()
