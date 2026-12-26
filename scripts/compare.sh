#!/usr/bin/env bash
# Local, isolated replay of the same Solution export by Lean and the pinned con-ron.
set -euo pipefail
cd "$(dirname "$0")/.."
# Replays use fixed defaults. Development concurrency is explicit in the log.
threads=${KONDO_DEV_THREADS:-1}
[[ $threads =~ ^[1-9][0-9]*$ ]] || { echo 'Invalid KONDO_DEV_THREADS' >&2; exit 2; }
export LEAN_NUM_THREADS="$threads" LEAN_IMPORT_WORKERS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
echo "Lean threads $threads"
unset LEAN_PATH LEAN_SRC_PATH
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
command -v bwrap >/dev/null
kernel=${CON_RON:?Set CON_RON to the absolute path of the pinned Linux con-ron}
# Bubblewrap requires a regular file at the destination of a bind mount.
kernel=$(realpath -e -- "$kernel")
test -f "$kernel" && test -x "$kernel" || exit 1
sha=ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de
printf '%s  %s\n' "$sha" "$kernel" | sha256sum --check -
mkdir -p .lake/audit
cfg="$(mktemp "$PWD/.lake/audit/comparator.XXXXXXXX")"
jobs=${KONDO_DEV_CONRON_JOBS:-2}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || { echo 'Invalid KONDO_DEV_CONRON_JOBS' >&2; exit 2; }
echo "con-ron jobs $jobs"
python3 -B - "$cfg" "$kernel" "$jobs" <<'PY'
import json
from pathlib import Path
import sys
c = json.loads(Path('comparator.json').read_text())
assert set(c) == {'challenge_module', 'solution_module', 'theorem_names', 'definition_names', 'permitted_axioms'}
assert c['challenge_module'] == 'Challenge' and c['solution_module'] == 'Solution'
assert c['theorem_names'] and c['permitted_axioms'] == ['propext','Classical.choice','Quot.sound']
c['external_kernels'] = {'con-ron': [sys.argv[2], '--jobs=' + sys.argv[3], '--verified']}
Path(sys.argv[1]).write_text(json.dumps(c))
print(len(c['theorem_names']), "theorems,", len(c['definition_names']), "definitions", flush=True)
PY
lake comparator --config "$cfg"
