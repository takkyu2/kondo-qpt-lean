#!/usr/bin/env bash
# From a checkout containing just the published sources.
set -euo pipefail
cd "$(dirname "$0")/.."
# Replays use fixed defaults. Development concurrency is explicit in the log.
threads=${KONDO_DEV_THREADS:-1}
[[ $threads =~ ^[1-9][0-9]*$ ]] || { echo 'Invalid KONDO_DEV_THREADS' >&2; exit 2; }
export LEAN_NUM_THREADS="$threads" LEAN_IMPORT_WORKERS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
echo "Lean threads $threads"
unset LEAN_PATH LEAN_SRC_PATH
python3 scripts/deps.py
lake build Challenge Solution
lake env lean -j"$threads" Axioms.lean
(
  echo Solution
  for f in Kondo/*.lean; do
    printf 'Kondo.%s\n' "$(basename "$f" .lean)"
  done
) > .lake/inventory.txt
lake env lean -j"$threads" --load-dynlib="$(lean --print-prefix)/lib/lean/libLake_shared.so" \
  --run scripts/Interface.lean comparator.json .lake/inventory.txt
