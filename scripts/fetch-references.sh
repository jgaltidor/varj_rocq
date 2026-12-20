#!/bin/sh
# Download the papers that docs/references.md maps to Rocq lemmas into
# references/, which is gitignored: the PDFs aren't ours to redistribute.
# Files already downloaded are kept. If the original link fails, the script
# falls back to the Internet Archive's copy.
set -eu

cd "$(dirname "$0")/.."
mkdir -p references

fetch() {
  name=$1 url=$2 archive=$3
  out="references/$name"
  if [ -s "$out" ]; then
    echo "have $out"
    return
  fi
  for u in "$url" "$archive"; do
    if curl -fsSL -o "$out.part" "$u" && head -c 5 "$out.part" | grep -q '%PDF-'; then
      mv "$out.part" "$out"
      echo "got  $out (from $u)"
      return
    fi
  done
  rm -f "$out.part"
  echo "failed to download $name" >&2
  return 1
}

status=0
fetch tamefj_cameron_ecoop08_full.pdf \
  https://ncameron.org/papers/cameron_ecoop08_full.pdf \
  https://web.archive.org/web/20260213042056/https://www.ncameron.org/papers/cameron_ecoop08_full.pdf || status=1
fetch altidor_dissertation.pdf \
  https://jgaltidor.github.io/dissertation.pdf \
  https://web.archive.org/web/20251101204640/http://jgaltidor.github.io/dissertation.pdf || status=1
fetch featherweight_java_toplas.pdf \
  https://www.cis.upenn.edu/~bcpierce/papers/fj-toplas.pdf \
  https://web.archive.org/web/20251101200300/https://www.cis.upenn.edu/~bcpierce/papers/fj-toplas.pdf || status=1
exit $status
