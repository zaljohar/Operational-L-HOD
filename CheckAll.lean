import Lean
import OperationalUniverses
import ConcreteZF
import AuditProof
open Lean
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  for (n, c) in env.constants do
    if !c.isTheorem then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot == `OperationalUniverses || m.getRoot == `ConcreteZF || m.getRoot == `AuditProof then
      count := count + 1
      for a in ← collectAxioms n do
        unless #[`propext, `Quot.sound, `Classical.choice].contains a do
          throwError m!"Unexpected axiom {a} in {n}"
        seen := seen.insert a
  if count == 0 then throwError "Empty scan"
  logInfo m!"Checked {count} project theorem constants. Axioms {seen.toList}"
