import ConcreteZF.OriginalRuleEquivalence

/-!
# The entire original relational hull is constructible

One finite first-order formula recognizes finite derivations of the exact
original rules. Separation inside the independently defined L collects all
such outputs. Extensionality turns this membership formula into an absolute
first-order graph of the complete set-valued hull.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.OriginalRules

open FormulaCompiler SetOperationDefinability FiniteTrace Constructibility

universe u

 def symbols : Fin (Fintype.card Op) → Op := (Fintype.equivFin Op).symm

 theorem symbols_surjective : Function.Surjective symbols := (Fintype.equivFin Op).symm.surjective

/-- This is a fixed finite formula; its free input is the base set X. -/
 def hullMembershipFormula : Formula 2 :=
  derivationFormula (rules (∅ : ZFSet.{0})) symbols seedFormula ruleGraph

 theorem constructible_insert {x A : ZFSet.{u}}
    (hx : Constructible x) (hA : Constructible A) : Constructible (insert x A) := by
  have h := constructible_union (constructible_singleton hx) hA
  have he : ({x} : ZFSet.{u}) ∪ A = insert x A := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_insert_iff]
  exact he ▸ h

 theorem hullMembershipFormula_correct {X y : ZFSet.{u}}
    (hX : Constructible X) (hy : Constructible y) :
    hullMembershipFormula.holds QR.zmem Constructible
      (extend y (fun _ : Fin 1 => X)) ↔ StageClosure.RelGenerated qrOps X y := by
  have h := derivationFormula_correct constructible_transitive omega_constructible
    empty_constructible (fun _ _ hx hA => constructible_insert hx hA)
    (fun _ hA => constructible_sUnion hA)
    (fun _ _ ha hb => constructible_qrPair ha hb)
    (fun _ hx => constructible_qrSnd hx)
    (rules X) (seed X) symbols symbols_surjective seedFormula ruleGraph X
    (fun _ hx => seedFormula_correct hX hx)
    (fun s a x ha hx => ruleGraph_correct s a x X ha hx hX)
    (fun _ hs => seed_constructible hX hs)
    (fun s a x ha hr => rule_constructible s a x ha hr) y hy
  exact h.trans (derivable_iff_relGenerated X y)

 theorem hullMembershipFormula_mem {X y : ZFSet.{u}}
    (hX : Constructible X) (hy : Constructible y) :
    hullMembershipFormula.holds QR.zmem Constructible
      (extend y (fun _ : Fin 1 => X)) ↔ y ∈ relationalHull qrOps X :=
  (hullMembershipFormula_correct hX hy).trans (mem_relationalHull qrOps rfl X y).symm

/-- The actual set collecting all finite outputs belongs to independent L. -/
 theorem relationalHull_constructible {X : ZFSet.{u}} (hX : Constructible X) :
    Constructible (relationalHull qrOps X) := by
  have hmembers : ∀ z, z ∈ relationalHull qrOps X → Constructible z :=
    fun _ hz => relationalHull_members_constructible hX hz
  obtain ⟨B, hBC, hbound⟩ := constructible_almostUniversal (relationalHull qrOps X) hmembers
  have hS := ConstructibleReflection.separation hullMembershipFormula
    (fun _ : Fin 1 => X) (fun _ => hX) B hBC
  have heq : ZFSet.sep
      (fun x => hullMembershipFormula.holds QR.zmem Constructible
        (extend x (fun _ : Fin 1 => X))) B = relationalHull qrOps X := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hzB, hp⟩
      exact (hullMembershipFormula_mem hX (constructible_transitive hBC hzB)).mp hp
    · intro hz
      exact ⟨hbound hz, (hullMembershipFormula_mem hX (hmembers z hz)).mpr hz⟩
  exact heq ▸ hS

 def hullGraph : Formula 2 := comprehensionGraph hullMembershipFormula

 theorem hullGraph_constructible {X Y : ZFSet.{u}}
    (hX : Constructible X) (hY : Constructible Y) :
    hullGraph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => X)) ↔ Y = relationalHull qrOps X := by
  exact comprehensionGraph_closure constructible_transitive hullMembershipFormula
    X (relationalHull qrOps X) Y hY
    (fun _ hz => relationalHull_members_constructible hX hz)
    (fun _ hz => hullMembershipFormula_mem hX hz)

end OperationalUniverses.ConcreteZF.OriginalRules
