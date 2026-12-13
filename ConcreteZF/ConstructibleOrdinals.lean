import ConcreteZF.Constructible
import ConcreteZF.OrdinalCodes
import ConcreteZF.LocalFormula

/-!
# All actual ordinals belong to the independent constructibility hierarchy

We prove rank(L_alpha) <= alpha, write an explicit bounded formula for being
an ordinal, and prove its absoluteness over transitive set domains.  Induction
then shows that ordinalSet(alpha) is the definable set of all ordinals in
L_alpha.  In particular omega is constructible; none of these conclusions
is taken as an input.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler DefinableClosure SetOperationDefinability QR Order

universe u

theorem rank_L_le (α : Ordinal.{u}) : ZFSet.rank (L α) ≤ α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp only [L_zero, ZFSet.rank_empty, le_refl]
  | add_one α ih =>
    change ZFSet.rank (L (Order.succ α)) ≤ Order.succ α
    rw [L_succ]
    apply ZFSet.rank_le_iff.mpr
    intro x hx
    exact lt_of_le_of_lt ((ZFSet.rank_mono (mem_Def_subset hx)).trans ih) (lt_succ α)
  | limit α hα ih =>
    apply ZFSet.rank_le_iff.mpr
    intro x hx
    obtain ⟨β, hβα, hxβ⟩ := (mem_L_limit α hα x).mp hx
    exact ((ZFSet.rank_lt_of_mem hxβ).trans_le (ih β hβα)).trans hβα

def transitiveFormula : Formula 1 :=
  forallFormula (forallFormula
    (impFormula (.conj (.member 0 1) (.member 1 2)) (.member 0 2)))

theorem transitiveFormula_absolute {X : ZFSet.{u}} (hX : X.IsTransitive)
    (v : Assignment ZFSet.{u} 1) (hv : v 0 ∈ X) :
    transitiveFormula.holds zmem (fun x => x ∈ X) v ↔ (v 0).IsTransitive := by
  simp only [transitiveFormula, LocalFormula.forall_holds, LocalFormula.imp_holds,
    Formula.holds]
  change (∀ a, a ∈ X → ∀ b, b ∈ X → (b ∈ a ∧ a ∈ v 0 → b ∈ v 0)) ↔
    (v 0).IsTransitive
  constructor
  · intro h a ha b hb
    have haX := hX (v 0) hv ha
    exact h a haX b (hX a haX hb) ⟨hb, ha⟩
  · intro h a _ b _ hba
    exact h a hba.2 hba.1

def ordinalFormula : Formula 1 := .conj transitiveFormula
  (forallFormula (impFormula (.member 0 1) (predAt transitiveFormula 0)))

theorem ordinalFormula_absolute {X : ZFSet.{u}} (hX : X.IsTransitive)
    (v : Assignment ZFSet.{u} 1) (hv : v 0 ∈ X) :
    ordinalFormula.holds zmem (fun x => x ∈ X) v ↔ (v 0).IsOrdinal := by
  simp only [ordinalFormula, Formula.holds, LocalFormula.forall_holds,
    LocalFormula.imp_holds, LocalFormula.predAt_holds]
  rw [transitiveFormula_absolute hX v hv]
  change ((v 0).IsTransitive ∧ ∀ a, a ∈ X → a ∈ v 0 →
    transitiveFormula.holds zmem (fun x => x ∈ X) (fun _ => a)) ↔ (v 0).IsOrdinal
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · rintro ⟨htr, h⟩
    refine ⟨htr, ?_⟩
    intro a ha
    have haX := hX (v 0) hv ha
    exact (transitiveFormula_absolute hX (fun _ => a) haX).mp (h a haX ha)
  · rintro ⟨htr, h⟩
    refine ⟨htr, ?_⟩
    intro a haX ha
    exact (transitiveFormula_absolute hX (fun _ => a) haX).mpr (h a ha)

/-- The actual ordinal alpha appears at its usual constructible successor
stage.  The equality with the set of ordinals in L_alpha is proved below. -/
theorem ordinalSet_mem_L_succ (α : Ordinal.{u}) : ordinalSet α ∈ L (succ α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rw [L_succ]
    apply (mem_Def_iff_formula (L α) (ordinalSet α)).mpr
    refine ⟨0, (fun i => Fin.elim0 i), ordinalFormula, (fun i => Fin.elim0 i), ?_⟩
    intro x
    constructor
    · intro hx
      obtain ⟨β, hβα, rfl⟩ := (mem_ordinalSet x α).mp hx
      have hxL : ordinalSet β ∈ L α :=
        L_monotone (succ β) α (succ_le_of_lt hβα) (ih β hβα)
      exact ⟨hxL, (ordinalFormula_absolute (L_transitive α) _ hxL).mpr
        (ordinalSet_isOrdinal β)⟩
    · rintro ⟨hxL, hφ⟩
      have hxOrd := (ordinalFormula_absolute (L_transitive α) _ hxL).mp hφ
      have hr : ZFSet.rank x < α := (ZFSet.rank_lt_of_mem hxL).trans_le (rank_L_le α)
      exact (mem_ordinalSet x α).mpr
        ⟨ZFSet.rank x, hr, (ordinalSet_rank_of_isOrdinal x hxOrd).symm⟩

theorem ordinalSet_constructible (α : Ordinal.{u}) : Constructible (ordinalSet α) :=
  ⟨succ α, ordinalSet_mem_L_succ α⟩

theorem isOrdinal_constructible {x : ZFSet.{u}} (hx : x.IsOrdinal) : Constructible x := by
  have h := ordinalSet_constructible (ZFSet.rank x)
  simpa only [ordinalSet_rank_of_isOrdinal x hx] using h

theorem natSet_isOrdinal (n : Nat) : (natSet.{u} n).IsOrdinal := by
  induction n with
  | zero => exact ZFSet.isOrdinal_empty
  | succ n ih =>
    apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    constructor
    · intro y hy z hz
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hy
      · exact ZFSet.mem_insert_iff.mpr (Or.inr hz)
      · exact ZFSet.mem_insert_iff.mpr (Or.inr (ih.isTransitive y hy hz))
    · intro y hy
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hy
      · exact ih
      · exact ih.mem hy

theorem omega_isOrdinal : ZFSet.omega.{u}.IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro y hy z hz
    have hyf := (finite_iff_mem_omega y).mpr hy
    exact (finite_iff_mem_omega z).mp (finite_transitive hyf hz)
  · intro y hy
    obtain ⟨n, rfl⟩ := (finite_iff_mem_omega y).mpr hy
    exact natSet_isOrdinal n

theorem omega_constructible : Constructible ZFSet.omega.{u} :=
  isOrdinal_constructible omega_isOrdinal

end OperationalUniverses.ConcreteZF.Constructibility
