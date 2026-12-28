#!/usr/bin/env bash
# Test .claude/skills/walkthrough/goto.sh, with a stand-in for VS Code's
# `code` command that records its arguments. Needs bash and python3, not VS
# Code or Rocq.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
goto="$root/.claude/skills/walkthrough/goto.sh"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
failed=0
expect() { # expect WHAT WANTED GOT
  if [ "$2" = "$3" ]; then echo "ok: $1"
  else echo "FAILED: $1: wanted '$2', got '$3'"; failed=1; fi
}

cli="$tmp/home/.vscode-server/bin/abc/bin/remote-cli"
mkdir -p "$cli"
printf '#!/bin/sh\necho "$2" > "%s/arg"\n' "$tmp" > "$cli/code"
chmod +x "$cli/code"
python3 -c 'import socket, sys; socket.socket(socket.AF_UNIX).bind(sys.argv[1])' "$tmp/s"

# `code` isn't on this PATH, as in the Claude Code panel.
mkdir "$tmp/bin"
for c in bash dirname head ls python3; do ln -s "$(command -v $c)" "$tmp/bin/$c"; done
run() { env -i HOME="$tmp/home" PATH="$tmp/bin" ${sock:+VSCODE_IPC_HOOK_CLI="$sock"} bash "$goto" "$@" 2>&1; }

sock="$tmp/s"
expect "finds code off the PATH" yes "$(run check)"
sock="$tmp/gone"
case "$(run check)" in no:*) r=no ;; *) r=yes ;; esac
expect "notices a closed window" no "$r"
sock=
case "$(run check)" in no:*) r=no ;; *) r=yes ;; esac
expect "notices there's no window" no "$r"
if run "$tmp/f.v:1" >/dev/null; then r=0; else r=$?; fi
expect "fails for a missing file" 2 "$r"

sock="$tmp/s"
cat > "$tmp/f.v" <<'V'
  intros H.
    exact Hv.   (* which is Hv. *)
  Proof. auto. Qed.
  { apply x. }
  assert (Γ = Γ).
Qed.
V
n=0
for want in 12 14 15 15 18 5; do
  n=$((n+1)); run "$tmp/f.v:$n" >/dev/null || true
  expect "column on line $n" "$tmp/f.v:$n:$want" "$(cat "$tmp/arg")"
done
run "$tmp/f.v:1:3" >/dev/null || true
expect "keeps a given column" "$tmp/f.v:1:3" "$(cat "$tmp/arg")"
if run "$tmp/f.v:99" >/dev/null; then r=0; else r=$?; fi
expect "fails for a missing line" 1 "$r"
exit "$failed"
