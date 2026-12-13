import ConcreteZF.ConstructibleOrdinals
import ConcreteZF.QRLocal

/-!
# Quine–Rosser operations preserve the independently defined L

These are local definability arguments inside actual levels of the independent
`Def` hierarchy.  Constructibility of every member is used only for obtaining
a stage bound; the defining formulas are supplied separately.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler Order

universe u

attribute [local instance] Classical.allZFSetDefinable

theorem constructible_tag0 {x : ZFSet.{u}} (hx : Constructible x) :
    Constructible (QR.tag0 x) := by
  obtain ⟨a, hxa, hωa⟩ := constructible_common_stage hx omega_constructible
  refine ⟨succ a, ?_⟩
  rw [L_succ]
  apply (mem_Def_iff_formula (L a) (QR.tag0 x)).mpr
  refine ⟨1, (fun _ => x), QR.tag0Body, (fun _ => hxa), ?_⟩
  intro z
  constructor
  · intro hz
    have hzX := QR.tag0_subset_of_transitive (L_transitive a) hωa hxa hz
    exact ⟨hzX, (QR.tag0Body_local (L_transitive a) hωa hxa hzX).mpr hz⟩
  · rintro ⟨hzX, hz⟩
    exact (QR.tag0Body_local (L_transitive a) hωa hxa hzX).mp hz

theorem constructible_tag1 {x : ZFSet.{u}} (hx : Constructible x) :
    Constructible (QR.tag1 x) := by
  obtain ⟨a, hxa, hωa⟩ := constructible_common_stage hx omega_constructible
  refine ⟨succ a, ?_⟩
  rw [L_succ]
  apply (mem_Def_iff_formula (L a) (QR.tag1 x)).mpr
  refine ⟨1, (fun _ => x), QR.tag1Body, (fun _ => hxa), ?_⟩
  intro z
  constructor
  · intro hz
    have hzX := QR.tag1_subset_of_transitive (L_transitive a) hωa hxa hz
    exact ⟨hzX, (QR.tag1Body_local (L_transitive a) hωa hxa hzX).mpr hz⟩
  · rintro ⟨hzX, hz⟩
    exact (QR.tag1Body_local (L_transitive a) hωa hxa hzX).mp hz

theorem constructible_qrPair {a b : ZFSet.{u}}
    (ha : Constructible a) (hb : Constructible b) : Constructible (QR.pair a b) := by
  have hp : ∀ z, z ∈ QR.pair a b → Constructible z := by
    intro z hz
    rcases (QR.mem_pair a b z).mp hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact constructible_tag0 (constructible_transitive ha hx)
    · exact constructible_tag1 (constructible_transitive hb hy)
  let bounds : ZFSet.{u} := insert ZFSet.omega (insert a (insert b (QR.pair a b)))
  have hbounds : ∀ z, z ∈ bounds → Constructible z := by
    intro z hz
    simp only [bounds, ZFSet.mem_insert_iff] at hz
    rcases hz with rfl | rfl | rfl | hz
    · exact omega_constructible
    · exact ha
    · exact hb
    · exact hp z hz
  obtain ⟨c, hc⟩ := constructible_stageBounded bounds hbounds
  have hωc : ZFSet.omega ∈ L c := hc (by simp only [bounds, ZFSet.mem_insert_iff, true_or])
  have hac : a ∈ L c := hc (by simp only [bounds, ZFSet.mem_insert_iff, true_or, or_true])
  have hbc : b ∈ L c := hc (by simp only [bounds, ZFSet.mem_insert_iff, true_or, or_true])
  have hpc : QR.pair a b ⊆ L c := by
    intro z hz
    exact hc (by simp only [bounds, ZFSet.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr hz)))
  refine ⟨succ c, ?_⟩
  rw [L_succ]
  apply (mem_Def_iff_formula (L c) (QR.pair a b)).mpr
  refine ⟨2, extend a (fun _ : Fin 1 => b), QR.pairBody, ?_, ?_⟩
  · intro i
    exact Fin.cases hac (fun _ => hbc) i
  · intro z
    constructor
    · intro hz
      exact ⟨hpc hz, (QR.pairBody_local (L_transitive c) hωc hac hbc (hpc hz)).mpr hz⟩
    · rintro ⟨hzX, hz⟩
      exact (QR.pairBody_local (L_transitive c) hωc hac hbc hzX).mp hz

end OperationalUniverses.ConcreteZF.Constructibility
