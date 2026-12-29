#!/usr/bin/env bash
# Print the proof state after each line of the proofs in a Rocq file: what
# VsRocq's goals panel shows as you step. Used by the /walkthrough Claude Code
# skill, and handy on its own.
#
#   scripts/proof-states.sh FILE [NAME]
#
# FILE is a .v file listed in _CoqProject, or an example's file in the copy
# that `make example-edit` builds (examples/box/build/theories/BoxRun.v);
# NAME, if given, limits the output to the proof of that Lemma, Theorem,
# Example, ... Run it from anywhere in the repository. Without `rocq` on the PATH, it runs itself in the
# official rocq/rocq-prover:9.2 Docker image, on a copy of the repository
# inside the container, so it doesn't leave that image's compiled files in
# your folder (the devcontainer's Rocq is built differently and can't load
# them).
#
# How it works: it copies FILE to a temporary directory and, on every line
# inside a proof (from `Proof.` up to `Qed.`, `Defined.`, `Admitted.` or
# `Abort.`) whose text ends with a period, optionally followed by closing
# braces (`auto. }`) and a one-line comment, appends
# ` Redirect "L<line>" Show.` to the same line, so Rocq writes the state after
# that line to its own file and error messages keep the original line
# numbers. A line ending inside a comment gets the command inside the comment
# too, where it does nothing, so that line prints no state. If the proof is broken, the states up to the
# error are printed, then Rocq's error. On a line that also ends the proof
# (`Proof. auto. Qed.`), the command goes before `Qed.`, so it shows the
# state before the proof is saved.
set -euo pipefail

usage() { echo "usage: scripts/proof-states.sh FILE [NAME]" >&2; exit 2; }
[ $# -ge 1 ] && [ $# -le 2 ] || usage

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
file="$1"; name="${2:-}"
case "$file" in /*) ;; *) file="$PWD/$file" ;; esac
[ -f "$file" ] || { echo "proof-states: no such file: $1" >&2; exit 2; }
rel="${file#"$root"/}"

# The project FILE belongs to: the nearest folder above it with a
# _CoqProject. It's the repository, or an example's copy of theories/
# (examples/box/build, from `make example-edit`).
project="$(cd "$(dirname "$file")" && pwd)"
while [ "$project" != / ] && [ ! -f "$project/_CoqProject" ]; do
  project="$(dirname "$project")"
done
[ "$project" != / ] || project="$root"
case "$rel" in
  examples/*/build/*) ;;
  examples/*/*.v)
    echo "proof-states: $rel compiles only in a copy: run \`make example-edit\`," >&2
    echo "then use $(dirname "$rel")/build/theories/$(basename "$rel")" >&2
    exit 2 ;;
esac

if ! command -v rocq >/dev/null 2>&1; then
  command -v docker >/dev/null 2>&1 \
    || { echo "proof-states: need rocq or docker on the PATH" >&2; exit 2; }
  exec docker run --rm --platform linux/amd64 -v "$root":/src:ro \
    rocq/rocq-prover:9.2 bash -c \
    'cp -r /src /tmp/w && cd /tmp/w && make -s clean >/dev/null 2>&1
    case "$1" in examples/*/build/*) make -s example-edit >/dev/null 2>&1 ;; esac
    exec scripts/proof-states.sh "$@"' \
    proof-states "$rel" ${name:+"$name"}
fi

# Compile the files FILE imports; -k so a broken FILE still leaves the
# others compiled.
make -s -k -C "$project" >/dev/null 2>&1 || true

# The options from _CoqProject, as `make` passes them: the load path (-Q and
# -R, with absolute directories) and each `-arg` option (such as warnings).
flags=()
read -r -a words <<< "$(sed 's/#.*//' "$project/_CoqProject" | tr '\n' ' ')"
i=0
while [ "$i" -lt "${#words[@]}" ]; do
  case "${words[$i]}" in
    -Q|-R) flags+=("${words[$i]}" "$project/${words[$((i+1))]}" "${words[$((i+2))]}"); i=$((i+3)) ;;
    -arg) flags+=("${words[$((i+1))]}"); i=$((i+2)) ;;
    *) i=$((i+1)) ;;
  esac
done

tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
base="$(basename "$file")"

# Run awk in $tmp: it writes its outputs to the current directory.
(cd "$tmp" && awk -v want="$name" '
  match($0, /^[[:space:]]*(Lemma|Theorem|Example|Corollary|Fact|Remark|Proposition|Definition|Fixpoint|Instance)[[:space:]]+[A-Za-z_][A-Za-z0-9_'"'"']*/) {
    split(substr($0, RSTART, RLENGTH), w, /[[:space:]]+/); cur = w[length(w)]
  }
  /^[[:space:]]*(Qed|Defined|Admitted|Abort)\./ { inproof = 0 }
  /^[[:space:]]*Proof\./ { inproof = 1 }
  {
    line = $0
    ends = (line ~ /(Qed|Defined|Admitted|Abort)\.[[:space:]]*$/)
    if (inproof && (want == "" || want == cur)) {
      if (ends) {
        # A proof on one line, such as "Proof. auto. Qed.": show the state
        # before its last command.
        sub(/(Qed|Defined|Admitted|Abort)\.[[:space:]]*$/, "Redirect \"L" NR "\" Show. &", line)
        print NR > "lines.txt"
      } else if (line ~ /\.([[:space:]]*\})*[[:space:]]*(\(\*([^*]|\*[^)])*\*\))?[[:space:]]*$/) {
        line = line " Redirect \"L" NR "\" Show."
        print NR > "lines.txt"
      }
    }
    if (ends) inproof = 0
    print line > "'"$base"'"
  }
' "$file")

if [ ! -s "$tmp/lines.txt" ]; then
  echo "proof-states: no proof lines found in $rel${name:+ for $name}" >&2
  exit 1
fi

status=0
(cd "$tmp" && rocq compile -q -output-directory "$tmp" "${flags[@]}" "$base" >compile.log 2>&1) || status=$?

while read -r n; do
  [ -f "$tmp/L$n.out" ] || continue
  printf '=== %s:%s  %s\n' "$rel" "$n" "$(sed -n "${n}p" "$file" | sed 's/^[[:space:]]*//')"
  cat "$tmp/L$n.out"
  echo
done < "$tmp/lines.txt"

if [ "$status" -ne 0 ]; then
  echo "=== Rocq stopped with an error:"
  sed -e "s|\"\(\./\)\{0,1\}$base\"|\"$rel\"|" -e "s|$tmp/||g" "$tmp/compile.log"
  exit 1
fi
