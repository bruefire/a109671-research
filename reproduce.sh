#!/usr/bin/env bash
set -euo pipefail
report_root="$(cd -- "$(dirname -- "$0")" && pwd)"
report_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
report_fc="${FC_DIR:-$report_root/.deps/formal-conjectures}"
export PATH="$HOME/.elan/bin:$PATH"
if [ ! -e "$report_fc/.git" ]; then
  mkdir -p "$(dirname -- "$report_fc")"
  git init -q "$report_fc"
  git -C "$report_fc" remote add origin https://github.com/google-deepmind/formal-conjectures.git
  git -C "$report_fc" fetch --depth 1 origin "$report_pin"
  git -C "$report_fc" checkout -q --detach FETCH_HEAD
fi
if [ "$(git -C "$report_fc" rev-parse HEAD)" != "$report_pin" ]; then
  printf 'FC_DIR must point to the pinned revision %s\n' "$report_pin" >&2
  exit 1
fi
if ! git -C "$report_fc" diff --quiet || ! git -C "$report_fc" diff --cached --quiet; then
  printf 'FC_DIR has tracked changes; use a clean checkout of the pinned revision.\n' >&2
  exit 1
fi
export LEAN_PATH="$report_root${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$report_root/build"
cd "$report_fc"
if [ "${SKIP_DEPENDENCY_SETUP:-0}" != 1 ]; then
  lake exe cache get
  lake build 'FormalConjectures.OEIS.«109671»'
fi
for report_module in Framework Dyadic Streaming Affine Deficit Modular Boundary BoundaryDeficit BoundaryCriterion SeedGraph FinitePowers BoundaryClassification SizeControl Reduction Audit; do
  printf 'Checking %s\n' "$report_module"
  lake env lean -R "$report_root" -o "$report_root/$report_module.olean" \
    "$report_root/$report_module.lean" > "$report_root/build/$report_module.log" 2>&1
done
python3 - "$report_root/build" <<'PY'
from pathlib import Path
import re,sys
allowed={'propext','Classical.choice','Quot.sound'}
reports=0
for path in Path(sys.argv[1]).glob('*.log'):
    text=path.read_text()
    for names in re.findall(r'depends on axioms:\s*\[([^]]*)\]',text,re.S):
        used={x.strip() for x in names.split(',') if x.strip()}
        if not used<=allowed:raise SystemExit(f'Unexpected axioms in {path.name}: {used-allowed}')
        reports+=1
if reports==0:raise SystemExit('No axiom reports found')
print(f'All modules passed; {reports} axiom reports checked.')
PY
