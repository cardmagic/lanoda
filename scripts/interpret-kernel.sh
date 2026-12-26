#!/bin/sh
# Run the kernel source in the Lucash interpreter, without the compiler.
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
[ $# -ge 1 ] || { echo "Usage: interpret-kernel.sh FILE [CHALLENGE]" >&2; exit 2; }
bundle=$(mktemp "${TMPDIR:-/tmp}/lanoda-kernel.XXXXXX")
trap 'rm -f "$bundle"' EXIT
{
  for module in rules arena natural check inductive primitive certificate load verify host; do
    sed -e '/^import /d' "$here/kernel/$module.lsh"
  done
  printf 'hostSecondPath="${2:-}"\nhost_open "$1"\nmain\n'
} > "$bundle"
ulimit -s 65520 2>/dev/null || true
LC_ALL=C lucash "$bundle" "$@"
