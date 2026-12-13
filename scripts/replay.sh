#!/usr/bin/env bash
# Invoke from the export directory with the appropriate comparator.json.
set -euo pipefail
log=$1
mkdir -p "$log"
log=$(realpath "$log")
if [[ -f solution.export.xz ]]; then
  unpack=$(mktemp -d)
  trap 'rm -f -- "$unpack"/{challenge,solution,negative}.export "$unpack"/{comparator,nanoda}.json; rmdir -- "$unpack"' EXIT
  cp comparator.json "$unpack/"
  for label in challenge solution negative; do
    xz -dc -- "$label.export.xz" > "$unpack/$label.export"
  done
  cd "$unpack"
fi
sha256sum -c "$log/exports.sha256"
run() {
  local name=$1 status=0
  shift
  "$@" > "$log/$name.log" 2>&1 || status=$?
  printf '%d\n' "$status" > "$log/$name.exit"
  printf '%s exit %d\n' "$name" "$status"
}
opt=()
if [[ ${WORKSPACE_ONLY:-0} == 1 ]]; then opt+=(--inadvisably-no-sandbox); fi
for candidate in solution negative; do
  run "comparator-$candidate" lake comparator --config=comparator.json --challenge-from-export=challenge.export --solution-from-export="$candidate.export" "${opt[@]}" --json
done
printf '{"use_stdin":false,"export_file_path":"%s/solution.export","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":1,"nat_extension":true,"string_extension":true}\n' "$PWD" > nanoda.json
run paranoid leanchecker-paranoid --silent --from-export solution.export &
p1=$!
run con-leche con-leche --verified --jobs=1 --progress=1000 solution.export &
p2=$!
run con-ron con-ron --verified --jobs=1 --progress=1000 solution.export &
p3=$!
run nanoda nanoda_bin nanoda.json
run lean4lean lean4lean --import solution.export
wait "$p1" "$p2" "$p3"
for c in comparator-solution paranoid con-leche con-ron nanoda lean4lean; do test "$(cat "$log/$c.exit")" = 0; done
test "$(cat "$log/comparator-negative.exit")" != 0
grep -q 'statement do not match' "$log/comparator-negative.log"
sha256sum -c "$log/exports.sha256"
echo 'All five locks accepted and the negative control was rejected.'
