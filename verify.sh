#!/bin/sh
# Check VarJ's soundness proof from scratch: build every file, check that no
# lemma relies on an assumption other than the class table CT, check the
# theorems for an example class table, and re-check the compiled proofs with
# rocqchk (`make verify`).
#
# Usage: ./verify.sh
#
# It uses `rocq` if it's on the PATH (the devcontainer, or Rocq 9.2 installed
# natively; see QUICKSTART.md), and otherwise the official
# rocq/rocq-prover:9.2 Docker image. Either way it builds in a temporary
# copy, so your own build files are left alone.
set -eu

root=$(cd "$(dirname "$0")" && pwd)

if ! command -v rocq >/dev/null 2>&1; then
  if ! command -v docker >/dev/null 2>&1; then
    echo "verify: needs Rocq 9.2 (rocq on the PATH) or Docker; see step 1 of QUICKSTART.md" >&2
    exit 2
  fi
  echo "verify: rocq isn't on the PATH, so using the rocq/rocq-prover:9.2 Docker image"
  echo "        (amd64; under emulation on Apple Silicon this takes several minutes)"
  exec docker run --rm --platform linux/amd64 -v "$root":/src:ro \
    rocq/rocq-prover:9.2 sh /src/verify.sh
fi

echo "verify: using $(rocq --version | head -n 1)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$root"
cp -R _CoqProject Makefile theories examples scripts "$tmp/"
cd "$tmp"
# Build from the sources only, not from build files of another Rocq.
find theories examples \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' \
  -o -name '*.glob' -o -name '*.aux' -o -name '*.v.d' \) -exec rm -f {} +

make verify
echo
echo "verify: VarJ's soundness proof checks out: progress_holds,"
echo "        subject_reduction_holds and type_soundness are proved for every"
echo "        well-formed class table; the class table CT is the only axiom."
