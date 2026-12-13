import ConcreteZF.LocalFormula
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Local correctness of QR formulas on transitive set domains

The point-shift and tag formulas are absolute whenever the transitive domain
contains omega and their input/output objects.  The graph of a full QR pair
additionally needs all members of that pair in the local domain.  This
support requirement is explicit; arbitrary transitive domains need not be
closed under QR tags.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.QR

open FormulaCompiler DefinableClosure SetOperationDefinability

universe u

attribute [local instance] Classical.allZFSetDefinable

theorem emptyFormula_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (v : Assignment ZFSet.{u} 1) (hv : v 0 ∈ X) :
    emptyFormula.holds zmem (fun x => x ∈ X) v ↔ v 0 = ∅ := by
  rw [emptyFormula, LocalFormula.forall_holds]
  change (∀ z : ZFSet.{u}, z ∈ X → z ∉ v 0) ↔ v 0 = ∅
  constructor
  · intro h
    apply (ZFSet.eq_empty _).mpr
    intro z hz
    exact h z (hX _ hv hz) hz
  · rintro hv z _
    rw [hv]
    exact ZFSet.notMem_empty z

theorem successorGraph_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    successorGraph.holds zmem (fun z => z ∈ X) (extend y (fun _ : Fin 1 => x)) ↔
      y = insert x x := by
  rw [successorGraph, LocalFormula.comprehension_holds]
  simp only [successorBody, LocalFormula.or_holds, Formula.holds]
  change (∀ z, z ∈ X → (z ∈ y ↔ z = x ∨ z ∈ x)) ↔ y = insert x x
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      exact (h z (hX y hy hz)).mp hz
    · intro hz
      have hzX : z ∈ X := hz.elim (fun he => he.symm ▸ hx) (fun hzx => hX x hx hzx)
      exact (h z hzX).mpr hz
  · rintro rfl z _
    exact ZFSet.mem_insert_iff

theorem empty_mem_of_omega_mem {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) : (∅ : ZFSet.{u}) ∈ X :=
  hX _ hω ZFSet.omega_zero

theorem inductiveFormula_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (v : Assignment ZFSet.{u} 1) (hv : v 0 ∈ X) :
    inductiveFormula.holds zmem (fun x => x ∈ X) v ↔ InductiveSet (v 0) := by
  simp only [inductiveFormula, Formula.holds, LocalFormula.predAt_holds,
    LocalFormula.forall_holds, LocalFormula.imp_holds, LocalFormula.unaryAt_holds]
  change ((∃ e, e ∈ X ∧
      (emptyFormula.holds zmem (fun z => z ∈ X) (fun _ => e) ∧ e ∈ v 0)) ∧
    ∀ x, x ∈ X → x ∈ v 0 → ∃ s, s ∈ X ∧
      (successorGraph.holds zmem (fun z => z ∈ X) (extend s (fun _ => x)) ∧
        s ∈ v 0)) ↔ InductiveSet (v 0)
  constructor
  · rintro ⟨⟨e, heX, he, hev⟩, hstep⟩
    have he0 := (emptyFormula_local hX (fun _ => e) heX).mp he
    subst e
    refine ⟨hev, ?_⟩
    intro x hxv
    have hxX := hX _ hv hxv
    obtain ⟨s, hsX, hs, hsv⟩ := hstep x hxX hxv
    have hseq := (successorGraph_local hX hxX hsX).mp hs
    exact hseq ▸ hsv
  · rintro ⟨he, hstep⟩
    have h0 := empty_mem_of_omega_mem hX hω
    refine ⟨⟨∅, h0, (emptyFormula_local hX (fun _ => ∅) h0).mpr rfl, he⟩, ?_⟩
    intro x hxX hxv
    have hs := hstep x hxv
    have hsX := hX _ hv hs
    exact ⟨insert x x, hsX, (successorGraph_local hX hxX hsX).mpr rfl, hs⟩

theorem omegaFormula_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (v : Assignment ZFSet.{u} 1) (hv : v 0 ∈ X) :
    omegaFormula.holds zmem (fun x => x ∈ X) v ↔ v 0 = ZFSet.omega := by
  simp only [omegaFormula, Formula.holds, LocalFormula.forall_holds,
    LocalFormula.imp_holds, LocalFormula.predAt_holds]
  rw [inductiveFormula_local hX hω v hv]
  change (InductiveSet (v 0) ∧ ∀ A, A ∈ X →
    inductiveFormula.holds zmem (fun z => z ∈ X) (fun _ => A) →
    ∀ z, z ∈ X → z ∈ v 0 → z ∈ A) ↔ v 0 = ZFSet.omega
  constructor
  · rintro ⟨hiv, hleast⟩
    have how := (inductiveFormula_local hX hω (fun _ => ZFSet.omega) hω).mpr omega_inductive
    apply ZFSet.ext
    intro z
    exact ⟨fun hz => hleast _ hω how z (hX _ hv hz) hz,
      fun hz => omega_least hiv hz⟩
  · intro hvω
    refine ⟨hvω.symm ▸ omega_inductive, ?_⟩
    intro A hAX hiA z _ hz
    have hA := (inductiveFormula_local hX hω (fun _ => A) hAX).mp hiA
    exact omega_least hA (hvω ▸ hz)

theorem finiteFormula_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (v : Assignment ZFSet.{u} 1) :
    finiteFormula.holds zmem (fun x => x ∈ X) v ↔ Finite (v 0) := by
  simp only [finiteFormula, Formula.holds, LocalFormula.predAt_holds]
  change (∃ w, w ∈ X ∧
    (omegaFormula.holds zmem (fun z => z ∈ X) (fun _ => w) ∧ v 0 ∈ w)) ↔ Finite (v 0)
  constructor
  · rintro ⟨w, hwX, hw, hxw⟩
    have hwω := (omegaFormula_local hX hω (fun _ => w) hwX).mp hw
    exact (finite_iff_mem_omega (v 0)).mpr (hwω ▸ hxw)
  · intro hx
    exact ⟨ZFSet.omega, hω,
      (omegaFormula_local hX hω (fun _ => ZFSet.omega) hω).mpr rfl,
      (finite_iff_mem_omega (v 0)).mp hx⟩

theorem shiftGraph_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    shiftGraph.holds zmem (fun z => z ∈ X) (extend y (fun _ : Fin 1 => x)) ↔
      y = shift x := by
  simp only [shiftGraph, LocalFormula.or_holds, Formula.holds,
    LocalFormula.predAt_holds, LocalFormula.unaryAt_holds]
  rw [finiteFormula_local hX hω]
  change (Finite x ∧ successorGraph.holds zmem (fun z => z ∈ X)
    (extend y (fun _ : Fin 1 => x)) ∨ ¬ Finite x ∧ y = x) ↔ y = shift x
  rw [successorGraph_local hX hx hy]
  classical
  by_cases hf : Finite x
  · simp only [hf, shift_of_finite hf, true_and, not_true_eq_false, false_and, or_false]
  · simp only [hf, shift_of_nonfinite hf, false_and, not_false_eq_true, true_and, false_or]

theorem tag0_subset_of_transitive {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x : ZFSet.{u}} (hx : x ∈ X) : tag0 x ⊆ X := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := ZFSet.mem_image.mp hz
  classical
  by_cases hf : Finite y
  · exact hX _ hω ((finite_iff_mem_omega (shift y)).mp (shift_finite hf))
  · rw [shift_of_nonfinite hf]
    exact hX _ hx hy

theorem tag1_subset_of_transitive {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x : ZFSet.{u}} (hx : x ∈ X) : tag1 x ⊆ X := by
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
  · exact empty_mem_of_omega_mem hX hω
  · exact tag0_subset_of_transitive hX hω hx hz

theorem tag0Body_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x z : ZFSet.{u}} (hx : x ∈ X) (hz : z ∈ X) :
    tag0Body.holds zmem (fun t => t ∈ X) (extend z (fun _ : Fin 1 => x)) ↔
      z ∈ tag0 x := by
  simp only [tag0Body, Formula.holds, LocalFormula.unaryAt_holds]
  change (∃ y, y ∈ X ∧ (y ∈ x ∧
    shiftGraph.holds zmem (fun t => t ∈ X) (extend z (fun _ => y)))) ↔ z ∈ tag0 x
  constructor
  · rintro ⟨y, hyX, hyx, hy⟩
    exact ZFSet.mem_image.mpr ⟨y, hyx, ((shiftGraph_local hX hω hyX hz).mp hy).symm⟩
  · intro h
    obtain ⟨y, hyx, hyz⟩ := ZFSet.mem_image.mp h
    have hyX := hX x hx hyx
    exact ⟨y, hyX, hyx, (shiftGraph_local hX hω hyX hz).mpr hyz.symm⟩

theorem tag0Graph_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    tag0Graph.holds zmem (fun z => z ∈ X) (extend y (fun _ : Fin 1 => x)) ↔
      y = tag0 x := by
  rw [tag0Graph, LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzX := hX y hy hz
      exact (tag0Body_local hX hω hx hzX).mp ((h z hzX).mp hz)
    · intro hz
      have hzX := tag0_subset_of_transitive hX hω hx hz
      exact (h z hzX).mpr ((tag0Body_local hX hω hx hzX).mpr hz)
  · rintro rfl z hz
    exact (tag0Body_local hX hω hx hz).symm

theorem tag1Body_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x z : ZFSet.{u}} (hx : x ∈ X) (hz : z ∈ X) :
    tag1Body.holds zmem (fun t => t ∈ X) (extend z (fun _ : Fin 1 => x)) ↔
      z ∈ tag1 x := by
  simp only [tag1Body, LocalFormula.or_holds, LocalFormula.predAt_holds]
  rw [emptyFormula_local hX _ hz, tag0Body_local hX hω hx hz]
  exact ZFSet.mem_insert_iff.symm

theorem tag1Graph_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    tag1Graph.holds zmem (fun z => z ∈ X) (extend y (fun _ : Fin 1 => x)) ↔
      y = tag1 x := by
  rw [tag1Graph, LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzX := hX y hy hz
      exact (tag1Body_local hX hω hx hzX).mp ((h z hzX).mp hz)
    · intro hz
      have hzX := tag1_subset_of_transitive hX hω hx hz
      exact (h z hzX).mpr ((tag1Body_local hX hω hx hzX).mpr hz)
  · rintro rfl z hz
    exact (tag1Body_local hX hω hx hz).symm

theorem pairBody_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {a b z : ZFSet.{u}}
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X) :
    pairBody.holds zmem (fun t => t ∈ X)
      (extend z (extend a (fun _ : Fin 1 => b))) ↔ z ∈ pair a b := by
  simp only [pairBody, LocalFormula.or_holds, Formula.holds, LocalFormula.unaryAt_holds]
  change ((∃ x, x ∈ X ∧ (x ∈ a ∧
      tag0Graph.holds zmem (fun t => t ∈ X) (extend z (fun _ => x)))) ∨
    (∃ y, y ∈ X ∧ (y ∈ b ∧
      tag1Graph.holds zmem (fun t => t ∈ X) (extend z (fun _ => y))))) ↔ z ∈ pair a b
  rw [mem_pair]
  constructor
  · rintro (⟨x, hxX, hxa, hx⟩ | ⟨y, hyX, hyb, hy⟩)
    · exact Or.inl ⟨x, hxa, (tag0Graph_local hX hω hxX hz).mp hx⟩
    · exact Or.inr ⟨y, hyb, (tag1Graph_local hX hω hyX hz).mp hy⟩
  · rintro (⟨x, hxa, hxz⟩ | ⟨y, hyb, hyz⟩)
    · have hxX := hX a ha hxa
      exact Or.inl ⟨x, hxX, hxa, (tag0Graph_local hX hω hxX hz).mpr hxz⟩
    · have hyX := hX b hb hyb
      exact Or.inr ⟨y, hyX, hyb, (tag1Graph_local hX hω hyX hz).mpr hyz⟩

/-- The pair graph needs the explicitly displayed support condition. -/
theorem pairGraph_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) {a b y : ZFSet.{u}}
    (ha : a ∈ X) (hb : b ∈ X) (hy : y ∈ X) (hsupport : pair a b ⊆ X) :
    pairGraph.holds zmem (fun z => z ∈ X)
      (extend y (extend a (fun _ : Fin 1 => b))) ↔ y = pair a b := by
  rw [pairGraph, LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzX := hX y hy hz
      exact (pairBody_local hX hω ha hb hzX).mp ((h z hzX).mp hz)
    · intro hz
      exact (h z (hsupport hz)).mpr ((pairBody_local hX hω ha hb (hsupport hz)).mpr hz)
  · rintro rfl z hz
    exact (pairBody_local hX hω ha hb hz).symm

theorem pair_subset_of_tagClosed {X : ZFSet.{u}} (hX : X.IsTransitive)
    (h0 : ∀ x, x ∈ X → tag0 x ∈ X) (h1 : ∀ x, x ∈ X → tag1 x ∈ X)
    {a b : ZFSet.{u}} (ha : a ∈ X) (hb : b ∈ X) : pair a b ⊆ X := by
  intro z hz
  rcases (mem_pair a b z).mp hz with ⟨x, hxa, rfl⟩ | ⟨y, hyb, rfl⟩
  · exact h0 x (hX a ha hxa)
  · exact h1 y (hX b hb hyb)

theorem pairGraph_local_of_tagClosed {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X)
    (h0 : ∀ x, x ∈ X → tag0 x ∈ X) (h1 : ∀ x, x ∈ X → tag1 x ∈ X)
    {a b y : ZFSet.{u}} (ha : a ∈ X) (hb : b ∈ X) (hy : y ∈ X) :
    pairGraph.holds zmem (fun z => z ∈ X)
      (extend y (extend a (fun _ : Fin 1 => b))) ↔ y = pair a b :=
  pairGraph_local hX hω ha hb hy (pair_subset_of_tagClosed hX h0 h1 ha hb)

end OperationalUniverses.ConcreteZF.QR
