#!/usr/bin/env bash
# Run after lake build, inside lake env. Only use an isolated workspace for the fallback.
set -euo pipefail
cd "$(dirname "$0")/.."
dir="$PWD/.lake/replay"
log="$PWD/verification/locks"
mkdir -p "$dir" "$log"
export LEAN_PATH="$dir:${LEAN_PATH-}"
test "$(lean --version | cut -d, -f1)" = 'Lean (version 4.36.0'
cp audit/SourceChallenge.lean.in "$dir/SourceChallenge.lean"
cp audit/Source{Solution,Negative}.lean "$dir/"
cp audit/comparator.json "$dir/"
for name in SourceChallenge SourceSolution SourceNegative; do
  lean --trust=0 -R "$dir" -o "$dir/$name.olean" "$dir/$name.lean" > "$log/$name.log" 2>&1
done
cd "$dir"
primitives=(Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam)
for label in Challenge Solution Negative; do
  leanexport "Source$label" -- Quot Quot.mk Quot.lift Quot.ind SourceAudit.full propext Classical.choice Quot.sound "${primitives[@]}" > "${label,,}.export" 2> "$log/$label-export.log"
  test -s "${label,,}.export"
  test ! -s "$log/$label-export.log"
done
sha256sum challenge.export solution.export negative.export > "$log/exports.sha256"
sha256sum Source*.lean comparator.json > "$log/fixtures.sha256"
bash ../../scripts/replay.sh "$log"
