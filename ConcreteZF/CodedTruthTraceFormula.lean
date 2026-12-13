import ConcreteZF.CodedTruthSeedFormula
import ConcreteZF.CodedTruthRuleGraphs

/-!
# Uniform first-order definability of all finite truth-set derivations

This formula is fixed independently of its domain parameter A. The syntax
only uses the three finite truth-operation rule graphs and the atomic seed
predicate; the finite-trace compiler supplies the unbounded finite iteration.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.CodedTruthTraceFormula

open FormulaCompiler StageClosure FiniteTrace CodedTruthDerivation CodedTruthRuleGraphs

universe u

/-- Free variables are `[truth-state, domain]`. -/
def generatedFormula : Formula 2 :=
  derivationFormula (rules (∅ : ZFSet.{0})) symbols
    CodedTruthSeedFormula.seedFormula ruleGraphs

theorem insert_relational (x A : ZFSet.{u})
    (hx : RelationalUniverse x) (hA : RelationalUniverse A) :
    RelationalUniverse (insert x A) := by
  have hs : RelationalUniverse ({x} : ZFSet.{u}) := global_singleton qrHierarchy hx
  have hu := global_binaryUnion qrHierarchy (hierarchy_directed qrOps rfl) hs hA
  have heq : ({x} : ZFSet.{u}) ∪ A = insert x A := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_insert_iff]
  exact heq ▸ hu

theorem generatedFormula_correct (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (z : ZFSet.{u}) (hz : RelationalUniverse z) :
    generatedFormula.holds QR.zmem RelationalUniverse (extend z (fun _ : Fin 1 => A)) ↔
      Derivable (rules A) (Seed A) z := by
  change (derivationFormula (rules A) symbols CodedTruthSeedFormula.seedFormula ruleGraphs).holds
    QR.zmem RelationalUniverse (extend z (fun _ : Fin 1 => A)) ↔ _
  apply derivationFormula_correct relationalUniverse_transitive
    RelationalReflection.omega_mem_relationalUniverse (global_empty qrHierarchy ⟨0⟩)
    insert_relational (fun _ h => global_unionSet qrHierarchy h)
    (fun _ _ ha hb => global_point_pair qrHierarchy (hierarchy_directed qrOps rfl) ha hb)
    (fun _ h => QRCodedHierarchy.global_snd qrExtras qrPairCoding.supportLaws qrHierarchy h)
    (rules A) (Seed A) symbols symbols_surjective CodedTruthSeedFormula.seedFormula ruleGraphs A
  · intro x hx
    exact CodedTruthSeedFormula.seedFormula_relational A x hA hx
  · intro s a x ha hx
    exact ruleGraphs_correct A hA s a x ha hx
  · exact seed_relational A hA
  · exact rule_relational A hA
  · exact hz

/-- The uniform formula selects precisely the actual truth sets of formulas
having the displayed finite arity. -/
theorem generatedFormula_truthSet (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (T : ZFSet.{u}) (hT : RelationalUniverse T) (n : Nat) :
    generatedFormula.holds QR.zmem RelationalUniverse
      (extend (encode n T) (fun _ : Fin 1 => A)) ↔
      ∃ p : Formula n, T = CodedTruthSets.truthSet A p := by
  have hstate : RelationalUniverse (encode n T) :=
    global_point_pair qrHierarchy (hierarchy_directed qrOps rfl)
      (finite_in_relationalUniverse _ ⟨n, rfl⟩) hT
  exact (generatedFormula_correct A hA _ hstate).trans (derivable_encode_iff A T n)

end OperationalUniverses.ConcreteZF.CodedTruthTraceFormula
