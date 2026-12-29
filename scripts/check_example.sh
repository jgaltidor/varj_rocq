#!/bin/sh
# Check that the soundness theorems hold for a concrete class table, so that
# CT_ok is not a hypothesis only an empty table meets (see examples/README.md).
#
# Usage: scripts/check_example.sh [EXAMPLE_DIR]          (default: examples/box)
#        scripts/check_example.sh --edit [EXAMPLE_DIR]
#
# In a temporary copy of theories/, replace the line `Parameter CT ...` of
# ClassTable.v by EXAMPLE_DIR/table.v.in, add EXAMPLE_DIR's .v files, build
# everything, and require that each `Print Assumptions` in them prints
# "Closed under the global context". The proofs in theories/ can't see
# inside the opaque CT, so they hold for this table as they are.
#
# With --edit, build that copy in EXAMPLE_DIR/build (gitignored) and keep it,
# to open the example's files in an editor: they don't compile where they
# are. The copy links to them, so editing them there edits the originals;
# its other files are copies. Run it again after changing theories/ or the
# class table; it rebuilds only what changed. It doesn't check assumptions.
#
# Run from the repository root, where `rocq` is available.
set -eu

edit=
if [ "${1-}" = --edit ]; then edit=1; shift; fi
ex=${1:-examples/box}
ex=${ex%/}
param='^Parameter CT : cname -> option classdef\.$'

if [ ! -f "$ex/table.v.in" ]; then
  echo "check_example: no class table $ex/table.v.in" >&2
  exit 1
fi
if [ "$(grep -c "$param" theories/ClassTable.v)" -ne 1 ]; then
  echo "check_example: theories/ClassTable.v has no line 'Parameter CT : cname -> option classdef.'" >&2
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Assemble the copy in $tmp.
mkdir "$tmp/theories"
cp theories/*.v "$tmp/theories/"
awk -v part="$ex/table.v.in" -v re="$param" '
  $0 ~ re { while ((getline line < part) > 0) print line; next }
  { print }' theories/ClassTable.v > "$tmp/theories/ClassTable.v"
cp _CoqProject Makefile "$tmp/"
for f in "$ex"/*.v; do
  cp "$f" "$tmp/theories/"
  echo "theories/$(basename "$f")" >> "$tmp/_CoqProject"
done

if [ -n "$edit" ]; then
  dir=$ex/build
  mkdir -p "$dir/theories"
  # Update only the files that changed, so make rebuilds only those.
  for f in _CoqProject Makefile $(cd "$tmp" && ls theories/*.v); do
    if [ -f "$ex/$(basename "$f")" ]; then
      [ -L "$dir/$f" ] || ln -sf "../../$(basename "$f")" "$dir/$f"
    elif ! cmp -s "$tmp/$f" "$dir/$f"; then
      cp "$tmp/$f" "$dir/$f"
    fi
  done
  # Remove files that are gone from theories/ or the example.
  for f in "$dir"/theories/*.v; do
    [ -f "$tmp/theories/$(basename "$f")" ] || rm -f "$f"
  done
  if ! make -C "$dir" > "$dir/build.log" 2>&1; then
    cat "$dir/build.log"
    echo "check_example: the example doesn't build; its files are in $dir/theories" >&2
    exit 1
  fi
  echo "Built $ex. Open these files to step through it:"
  for f in "$ex"/*.v; do echo "  $dir/theories/$(basename "$f")"; done
  exit 0
fi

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
echo "Example $ex: CT_ok holds, and $closed results use no assumptions"
