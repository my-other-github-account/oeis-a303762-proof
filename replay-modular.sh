#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/modular"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for f in TargetDefs Core303762 NumPop Digits Bridge236 Relations236 Grels236 Bits236 Cond236 StepTwo236 StepOne236 Whole236 Exact236; do lean -j1 -o "$f.olean" "$f.lean"; done
