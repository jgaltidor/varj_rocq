#!/usr/bin/env bash
# Set VsRocq's proof mode for this devcontainer (or other VS Code remote):
#   proof-mode.sh continuous | manual
# It writes vsrocq.proof.mode to VS Code's remote ("machine") settings, which
# live in the container, outside the repository, and override the learner's own
# User settings here only. It fails, changing nothing, if there are none
# (VS Code isn't remote) or if the file isn't plain JSON (it may have comments).
set -euo pipefail

case "${1-}" in
  manual) mode=0 ;;
  continuous) mode=1 ;;
  *) echo "usage: $0 continuous|manual" >&2; exit 2 ;;
esac

dir=
for d in "$HOME/.vscode-server" "$HOME/.vscode-remote"; do
  if [ -d "$d/data/Machine" ]; then dir="$d/data/Machine"; break; fi
done
if [ -z "$dir" ]; then
  echo "no VS Code remote settings here; change the setting in VS Code" >&2
  exit 1
fi

python3 -I - "$dir/settings.json" "$mode" <<'PY'
import json, os, sys
path, mode = sys.argv[1], int(sys.argv[2])
text = ""
if os.path.exists(path):
    with open(path, encoding="utf-8") as f:
        text = f.read()
try:
    settings = json.loads(text) if text.strip() else {}
except ValueError:
    sys.exit(f"{path} isn't plain JSON; not changed. Change the setting in VS Code")
settings["vsrocq.proof.mode"] = mode
with open(path, "w", encoding="utf-8") as f:
    json.dump(settings, f, indent="\t", ensure_ascii=False)
    f.write("\n")
print(f"vsrocq.proof.mode = {mode} in {path}")
PY
