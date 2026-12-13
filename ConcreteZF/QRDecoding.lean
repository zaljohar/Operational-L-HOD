import ConcreteZF.QRLocal

/-!
# Local first-order definitions for the QR inverse tag and decoders

The inverse-tag membership equation is `z ∈ untag x ↔ shift z ∈ x`.
Likewise the two decoder membership equations test `tag0 z ∈ x` and
`tag1 z ∈ x`.  They provide short genuine first-order formulas whose local
correctness is proved below.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.QR

open FormulaCompiler DefinableClosure SetOperationDefinability

universe u

attribute [local instance] Classical.allZFSetDefinable

theorem unshift_mem_or_eq {t : ZFSet.{u}} (ht : t ≠ ∅) :
    unshift t ∈ t ∨ unshift t = t := by
  classical
  by_cases hf : Finite t
  · obtain ⟨n, rfl⟩ := hf
    cases n with
    | zero => exact False.elim (ht rfl)
    | succ n =>
      have hshift : shift (natSet.{u} n) = natSet (n + 1) :=
        shift_of_finite ⟨n, rfl⟩
      have hinv : unshift (natSet.{u} (n + 1)) = natSet n := by
        rw [← hshift, unshift_shift]
      exact Or.inl (hinv.symm ▸ ZFSet.mem_insert (natSet n) (natSet n))
  · exact Or.inr (by simpa only [shift_of_nonfinite hf] using unshift_shift t)

theorem mem_untag_iff (x z : ZFSet.{u}) : z ∈ untag x ↔ shift z ∈ x := by
  constructor
  · intro hz
    obtain ⟨t, ht, htz⟩ := ZFSet.mem_image.mp hz
    obtain ⟨htx, htne⟩ := ZFSet.mem_sep.mp ht
    rw [← htz, shift_unshift htne]
    exact htx
  · intro hz
    exact ZFSet.mem_image.mpr ⟨shift z,
      ZFSet.mem_sep.mpr ⟨hz, shift_ne_empty z⟩, unshift_shift z⟩

theorem mem_fst_iff (x z : ZFSet.{u}) : z ∈ fst x ↔ tag0 z ∈ x := by
  constructor
  · intro hz
    obtain ⟨t, ht, htz⟩ := ZFSet.mem_image.mp hz
    obtain ⟨htx, ht0⟩ := ZFSet.mem_sep.mp ht
    rw [← htz, tag0_untag ht0]
    exact htx
  · intro hz
    exact ZFSet.mem_image.mpr ⟨tag0 z,
      ZFSet.mem_sep.mpr ⟨hz, empty_not_mem_tag0 z⟩, untag_tag0 z⟩

theorem mem_snd_iff (x z : ZFSet.{u}) : z ∈ snd x ↔ tag1 z ∈ x := by
  constructor
  · intro hz
    obtain ⟨t, ht, htz⟩ := ZFSet.mem_image.mp hz
    obtain ⟨htx, ht0⟩ := ZFSet.mem_sep.mp ht
    rw [← htz, tag1_untag ht0]
    exact htx
  · intro hz
    exact ZFSet.mem_image.mpr ⟨tag1 z,
      ZFSet.mem_sep.mpr ⟨hz, empty_mem_tag1 z⟩, untag_tag1 z⟩

theorem untag_subset_of_transitive {X : ZFSet.{u}} (hX : X.IsTransitive)
    {x : ZFSet.{u}} (hx : x ∈ X) : untag x ⊆ X := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := ZFSet.mem_image.mp hz
  obtain ⟨htx, htne⟩ := ZFSet.mem_sep.mp ht
  have htX := hX x hx htx
  rcases unshift_mem_or_eq htne with hmem | heq
  · exact hX t htX hmem
  · exact heq.symm ▸ htX

def untagBody : Formula 2 :=
  .existsFirst (.conj (.member 0 2) (unaryAt shiftGraph 0 1))

def untagGraph : Formula 2 := comprehensionGraph untagBody

def fstBody : Formula 2 :=
  .existsFirst (.conj (.member 0 2) (unaryAt tag0Graph 0 1))

def fstGraph : Formula 2 := comprehensionGraph fstBody

def sndBody : Formula 2 :=
  .existsFirst (.conj (.member 0 2) (unaryAt tag1Graph 0 1))

def sndGraph : Formula 2 := comprehensionGraph sndBody

theorem untagBody_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x z : ZFSet.{u}} (hx : x ∈ X) (hz : z ∈ X) :
    untagBody.holds zmem (fun t => t ∈ X) (extend z (fun _ : Fin 1 => x)) ↔
      z ∈ untag x := by
  simp only [untagBody, Formula.holds, LocalFormula.unaryAt_holds]
  change (∃ t, t ∈ X ∧ (t ∈ x ∧
    shiftGraph.holds zmem (fun t => t ∈ X) (extend t (fun _ => z)))) ↔ z ∈ untag x
  rw [mem_untag_iff]
  constructor
  · rintro ⟨t, htX, htx, ht⟩
    exact (shiftGraph_local hX hω hz htX).mp ht ▸ htx
  · intro hzx
    have htX := hX x hx hzx
    exact ⟨shift z, htX, hzx, (shiftGraph_local hX hω hz htX).mpr rfl⟩

theorem untagGraph_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    untagGraph.holds zmem (fun z => z ∈ X) (extend y (fun _ : Fin 1 => x)) ↔
      y = untag x := by
  rw [untagGraph, LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzX := hX y hy hz
      exact (untagBody_local hX hω hx hzX).mp ((h z hzX).mp hz)
    · intro hz
      have hzX := untag_subset_of_transitive hX hx hz
      exact (h z hzX).mpr ((untagBody_local hX hω hx hzX).mpr hz)
  · rintro rfl z hz
    exact (untagBody_local hX hω hx hz).symm

theorem fstBody_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x z : ZFSet.{u}} (hx : x ∈ X) (hz : z ∈ X) :
    fstBody.holds zmem (fun t => t ∈ X) (extend z (fun _ : Fin 1 => x)) ↔
      z ∈ fst x := by
  simp only [fstBody, Formula.holds, LocalFormula.unaryAt_holds]
  change (∃ t, t ∈ X ∧ (t ∈ x ∧
    tag0Graph.holds zmem (fun t => t ∈ X) (extend t (fun _ => z)))) ↔ z ∈ fst x
  rw [mem_fst_iff]
  constructor
  · rintro ⟨t, htX, htx, ht⟩
    exact (tag0Graph_local hX hω hz htX).mp ht ▸ htx
  · intro hzx
    have htX := hX x hx hzx
    exact ⟨tag0 z, htX, hzx, (tag0Graph_local hX hω hz htX).mpr rfl⟩

theorem sndBody_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x z : ZFSet.{u}} (hx : x ∈ X) (hz : z ∈ X) :
    sndBody.holds zmem (fun t => t ∈ X) (extend z (fun _ : Fin 1 => x)) ↔
      z ∈ snd x := by
  simp only [sndBody, Formula.holds, LocalFormula.unaryAt_holds]
  change (∃ t, t ∈ X ∧ (t ∈ x ∧
    tag1Graph.holds zmem (fun t => t ∈ X) (extend t (fun _ => z)))) ↔ z ∈ snd x
  rw [mem_snd_iff]
  constructor
  · rintro ⟨t, htX, htx, ht⟩
    exact (tag1Graph_local hX hω hz htX).mp ht ▸ htx
  · intro hzx
    have htX := hX x hx hzx
    exact ⟨tag1 z, htX, hzx, (tag1Graph_local hX hω hz htX).mpr rfl⟩

end OperationalUniverses.ConcreteZF.QR
