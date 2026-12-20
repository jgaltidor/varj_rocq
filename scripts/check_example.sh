#!/bin/sh
# Check that the soundness theorems hold for a concrete class table, so that
# CT_ok is not a hypothesis only an empty table meets (see examples/README.md).
#
# Usage: scripts/check_example.sh [EXAMPLE_DIR]   (default: examples/box)
#
# In a temporary copy of theories/, replace the line `Parameter CT ...` of
# ClassTable.v by EXAMPLE_DIR/table.v.in, add EXAMPLE_DIR's .v files, build
# everything, and require that each `Print Assumptions` in them prints
# "Closed under the global context". The proofs in theories/ can't see
# inside the opaque CT, so they hold for this table as they are.
# Run from the repository root, where `rocq` is available.
set -eu

ex=${1:-examples/box}
param='^Parameter CT : cname -> option classdef\.$'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

if [ "$(grep -c "$param" theories/ClassTable.v)" -ne 1 ]; then
  echo "check_example: theories/ClassTable.v has no line 'Parameter CT : cname -> option classdef.'" >&2
  exit 1
fi

mkdir "$tmp/theories"
cp theories/*.v "$tmp/theories/"
awk -v part="$ex/table.v.in" -v re="$param" '
  $0 ~ re { while ((getline line < part) > 0) print line; next }
  { print }' theories/ClassTable.v > "$tmp/theories/ClassTable.v"

cp _CoqProject "$tmp/"
for f in "$ex"/*.v; do
  cp "$f" "$tmp/theories/"
  echo "theories/$(basename "$f")" >> "$tmp/_CoqProject"
done

cd "$tmp"
rocq makefile -f _CoqProject -o Makefile.rocq > /dev/null
make -f Makefile.rocq > build.log 2>&1 || { cat build.log; exit 1; }

printed=$(grep -c '^Print Assumptions' theories/*.v | awk -F: '{ n += $2 } END { print n }')
closed=$(grep -c 'Closed under the global context' build.log || true)
if [ "$closed" -ne "$printed" ]; then
  cat build.log
  echo "check_example: expected $printed results closed under the global context, got $closed" >&2
  exit 1
fi
echo "Example $ex: CT_ok holds, and $closed soundness results use no assumptions"
