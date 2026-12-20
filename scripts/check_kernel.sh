#!/bin/sh
# Re-check every compiled file with rocqchk, Rocq's standalone proof checker,
# which checks the .vo files independently of the compiler that wrote them.
# Fail unless its summary lists CT as the only axiom and nothing that relies
# on type-in-type, unsafe fixpoints or assumed positivity.
# Run after `make`, from the repository root, where `rocq` is available.
set -eu

vos=$(grep -E '^[A-Za-z_/]+\.v$' _CoqProject | sed 's/\.v$/.vo/')
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# shellcheck disable=SC2086
rocqchk -silent -o -Q theories VarJ $vos > "$tmp/out.txt" 2>&1 || { cat "$tmp/out.txt"; exit 1; }

# The entries listed under "* Axioms:", up to the next "* " line.
axioms=$(awk '/^\* Axioms:/ { on = 1; next } /^\* / { on = 0 } on && NF { print $1 }' "$tmp/out.txt")
bad=0
[ "$axioms" = "VarJ.ClassTable.CT" ] || bad=1
for what in "type-in-type" "unsafe (co)fixpoints" "positivity is assumed"; do
  grep -F "$what" "$tmp/out.txt" | grep -qF '<none>' || bad=1
done
if [ "$bad" -ne 0 ]; then
  cat "$tmp/out.txt"
  echo "check_kernel: rocqchk's summary lists more than the axiom CT" >&2
  exit 1
fi
echo "rocqchk re-checked $(echo $vos | wc -w | tr -d ' ') files; only axiom: CT"
