#!/usr/bin/env bash
# Move the cursor in the learner's VS Code window:
#   goto.sh check                 can it? prints "yes" or "no: REASON"
#   goto.sh FILE:LINE             to just after the command that ends on LINE
#   goto.sh FILE:LINE:COLUMN      to that column
# With FILE:LINE, the column is just after the line's last command, before a
# comment that follows it, and, on a line that also ends the proof
# (`Proof. auto. Qed.`), before `Qed.`: where VsRocq shows the state that
# scripts/proof-states.sh prints for that line. FILE is relative to the
# repository's root, or absolute.
#
# It uses `code` from the PATH or, since the Claude Code panel doesn't always
# pass on the PATH entry for VS Code's remote CLI, finds that CLI in VS Code's
# server folder. It exits with 1, saying why, if it can't move the cursor.
# (The remote CLI itself exits with 0 when it isn't connected to a window.)
set -euo pipefail

usage() { echo "usage: $0 check | FILE:LINE[:COLUMN]" >&2; exit 2; }
[ $# -eq 1 ] || usage
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"

code="$(command -v code || true)"
if [ -z "$code" ]; then
  # Newest first: old servers stay installed after VS Code is updated.
  code="$(ls -t "$HOME"/.vscode-server*/bin/*/bin/remote-cli/code* \
               "$HOME"/.vscode-server*/cli/servers/*/server/bin/remote-cli/code* \
               "$HOME"/.vscode-remote/bin/*/bin/remote-cli/code* 2>/dev/null \
          | head -n 1 || true)"
fi

reason=
if [ -z "$code" ]; then
  reason="VS Code's command-line tool, code, isn't installed here"
else
  # The remote CLI reaches the window through this socket. A desktop `code`
  # (no VS Code server) doesn't need it.
  case "$code" in
    */remote-cli/*)
      if [ -z "${VSCODE_IPC_HOOK_CLI:-}" ]; then
        reason="not started from a VS Code window (VSCODE_IPC_HOOK_CLI isn't set)"
      elif [ ! -S "$VSCODE_IPC_HOOK_CLI" ]; then
        reason="the VS Code window that started this session has closed or reloaded"
      fi ;;
  esac
fi

if [ "$1" = check ]; then
  if [ -n "$reason" ]; then echo "no: $reason"; else echo yes; fi
  exit 0
fi

[[ "$1" =~ ^(.+):([0-9]+):([0-9]+)$ || "$1" =~ ^(.+):([0-9]+)$ ]] || usage
file="${BASH_REMATCH[1]}" line="${BASH_REMATCH[2]}" column="${BASH_REMATCH[3]:-}"
case "$file" in /*) ;; *) file="$root/$file" ;; esac
[ -f "$file" ] || { echo "goto: no such file: $file" >&2; exit 2; }

if [ -z "$column" ]; then
  # VS Code counts columns in UTF-16 units, from 1.
  column="$(python3 -I - "$file" "$line" <<'PY'
import re, sys
with open(sys.argv[1], encoding="utf-8") as f:
    lines = f.read().split("\n")
n = int(sys.argv[2])
if not 1 <= n <= len(lines):
    sys.exit(f"goto: {sys.argv[1]} has no line {n}")
text = lines[n - 1].rstrip()
m = re.match(r"(.*?\.(?:\s*\})*)\s*\(\*(?:[^*]|\*(?!\)))*\*\)$", text)
if m:
    text = m.group(1)
m = re.match(r"(.*\S)\s*\b(?:Qed|Defined|Admitted|Abort)\.$", text)
if m:
    text = m.group(1)
print(len(text.encode("utf-16-le")) // 2 + 1)
PY
)"
fi

[ -z "$reason" ] || { echo "goto: can't move the cursor: $reason" >&2; exit 1; }
"$code" -g "$file:$line:$column" >&2 || { echo "goto: $code failed" >&2; exit 1; }
echo "asked VS Code to go to ${file#"$root"/}:$line:$column"
