#!/usr/bin/env bash
# Show or set VsRocq's proof mode for this devcontainer (or other VS Code
# remote):
#   proof-mode.sh status | continuous | manual
# status prints the mode set in this repository's .vscode/settings.json, which
# takes precedence, or in the remote settings: "continuous", "manual", or
# "unknown" if neither sets it (the User settings, on the learner's computer,
# may) or one can't be read. It changes nothing.
# continuous and manual set it: the script writes vsrocq.proof.mode to VS Code's remote ("machine") settings, which
# live in the container, outside the repository, and override the learner's own
# User settings here only. It fails, changing nothing, if there are none
# (VS Code isn't remote) or if the file isn't plain JSON (it may have comments).
set -euo pipefail

case "${1-}" in
  status) mode=status ;;
  manual) mode=0 ;;
  continuous) mode=1 ;;
  *) echo "usage: $0 status|continuous|manual" >&2; exit 2 ;;
esac

dir=
for d in "$HOME/.vscode-server" "$HOME/.vscode-remote"; do
  if [ -d "$d/data/Machine" ]; then dir="$d/data/Machine"; break; fi
done

if [ "$mode" = status ]; then
  workspace="$(cd "$(dirname "$0")/../../.." && pwd)/.vscode/settings.json"
  python3 -I - "$workspace" ${dir:+"$dir/settings.json"} <<'PY'
import json, sys
for path in sys.argv[1:]:
    try:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        settings = json.loads(text) if text.strip() else {}
    except FileNotFoundError:
        continue
    except (OSError, ValueError):
        break  # it may set the mode, but we can't tell
    if "vsrocq.proof.mode" in settings:
        mode = settings["vsrocq.proof.mode"]
        print({0: "manual", 1: "continuous"}.get(mode, "unknown"))
        sys.exit()
print("unknown")
PY
  exit
fi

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
