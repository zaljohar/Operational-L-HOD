import ConcreteZF.Constructible

/-!
# Extracting constructible sets from local defining formulas

The output members, finite parameters, and any additional support objects are
first bounded in an actual L stage. A cofinal family of suitable later stages
then supplies the local definition. This is useful when a relational coding
requires levels closed under specific coding functions.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler

universe u

/-- A definable subset of a sufficiently large suitable level belongs to the
next L stage. All the bounding and parameter packaging is constructed here.

`good` describes additional local support requirements, and `cofinal` is
typically supplied by the proved closed-level construction. The remaining
formula premise concerns its semantics, not constructibility of the output.
-/
theorem constructible_of_local_formula
    (Y : ZFSet.{u}) {n : Nat} (params : Assignment ZFSet.{u} n)
    (p : Formula (n + 1))
    (hY : ∀ z, z ∈ Y → Constructible z)
    (hparams : ∀ i, Constructible (params i))
    (extra : ZFSet.{u}) (hextra : ∀ z, z ∈ extra → Constructible z)
    (good : Ordinal.{u} → Prop)
    (cofinal : ∀ a, ∃ b, a ≤ b ∧ good b)
    (hspec : ∀ a, good a → (∀ i, params i ∈ L a) → extra ⊆ L a →
      ∀ z, z ∈ L a →
        (p.holds (fun x y => x ∈ y) (fun x => x ∈ L a) (extend z params) ↔ z ∈ Y)) :
    Constructible Y := by
  let bounds := Y ∪ (ZFSet.range params ∪ extra)
  have hbounds : ∀ z, z ∈ bounds → Constructible z := by
    intro z hz
    rcases ZFSet.mem_union.mp hz with hzY | hzrest
    · exact hY z hzY
    · rcases ZFSet.mem_union.mp hzrest with hzparams | hzextra
      · obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hzparams
        exact hparams i
      · exact hextra z hzextra
  obtain ⟨a, ha⟩ := constructible_stageBounded bounds hbounds
  obtain ⟨b, hab, hgood⟩ := cofinal a
  have hb : bounds ⊆ L b := by
    intro z hz
    exact L_monotone a b hab (ha hz)
  have hYb : Y ⊆ L b := by
    intro z hz
    exact hb (ZFSet.mem_union.mpr (Or.inl hz))
  have hpb : ∀ i, params i ∈ L b := by
    intro i
    exact hb (ZFSet.mem_union.mpr (Or.inr
      (ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_range.mpr ⟨i, rfl⟩)))))
  have heb : extra ⊆ L b := by
    intro z hz
    exact hb (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_union.mpr (Or.inr hz))))
  refine ⟨Order.succ b, ?_⟩
  rw [L_succ]
  apply (mem_Def_iff_formula (L b) Y).mpr
  refine ⟨n, params, p, hpb, ?_⟩
  intro z
  constructor
  · intro hz
    exact ⟨hYb hz, (hspec b hgood hpb heb z (hYb hz)).mpr hz⟩
  · rintro ⟨hzb, hformula⟩
    exact (hspec b hgood hpb heb z hzb).mp hformula

theorem constructible_of_formula_at_all_large_levels
    (Y : ZFSet.{u}) {n : Nat} (params : Assignment ZFSet.{u} n)
    (p : Formula (n + 1))
    (hY : ∀ z, z ∈ Y → Constructible z)
    (hparams : ∀ i, Constructible (params i))
    (extra : ZFSet.{u}) (hextra : ∀ z, z ∈ extra → Constructible z)
    (hspec : ∀ a, (∀ i, params i ∈ L a) → extra ⊆ L a →
      ∀ z, z ∈ L a →
        (p.holds (fun x y => x ∈ y) (fun x => x ∈ L a) (extend z params) ↔ z ∈ Y)) :
    Constructible Y := by
  exact constructible_of_local_formula Y params p hY hparams extra hextra
    (fun _ => True) (fun a => ⟨a, le_rfl, True.intro⟩)
    (fun a _ hp he => hspec a hp he)

end OperationalUniverses.ConcreteZF.Constructibility
