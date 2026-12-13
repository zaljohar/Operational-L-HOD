#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
lean --version > verification/lean-version.txt
python3 scripts/audit_sources.py | tee verification/source-audit.txt
lake build 2>&1 | tee verification/build.log
lake env lean --trust=0 Audit.lean 2>&1 | tee verification/axioms-and-signatures.txt
lake env lean --trust=0 CheckAll.lean 2>&1 | tee verification/all-theorems.log
lake env bash scripts/locks.sh
