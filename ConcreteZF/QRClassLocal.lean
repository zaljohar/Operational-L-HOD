import ConcreteZF.LocalFormula
import Mathlib.SetTheory.ZFC.Ordinal
import ConcreteZF.RelationalOrdinals

/-!
# QR formula absoluteness on transitive classes

The point-shift and tag formulas are absolute whenever the transitive class
contains omega and their input/output objects.  The graph of a full QR pair
additionally needs all members of that pair in the local domain.  This
support requirement is explicit; arbitrary transitive domains need not be
closed under QR tags.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.QR.ClassLocal

open FormulaCompiler DefinableClosure SetOperationDefinability

universe u

attribute [local instance] Classical.allZFSetDefinable

theorem emptyFormula_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (v : Assignment ZFSet.{u} 1) (hv : C (v 0)) :
    emptyFormula.holds zmem C v ↔ v 0 = ∅ := by
  rw [emptyFormula, LocalFormula.forall_holds]
  change (∀ z : ZFSet.{u}, C z → z ∉ v 0) ↔ v 0 = ∅
  constructor
  · intro h
    apply (ZFSet.eq_empty _).mpr
    intro z hz
    exact h z (hX _ hv hz) hz
  · rintro hv z _
    rw [hv]
    exact ZFSet.notMem_empty z

theorem successorGraph_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    {x y : ZFSet.{u}} (hx : C x) (hy : C y) :
    successorGraph.holds zmem C (extend y (fun _ : Fin 1 => x)) ↔
      y = insert x x := by
  rw [successorGraph, LocalFormula.comprehension_holds]
  simp only [successorBody, LocalFormula.or_holds, Formula.holds]
  change (∀ z, C z → (z ∈ y ↔ z = x ∨ z ∈ x)) ↔ y = insert x x
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      exact (h z (hX y hy hz)).mp hz
    · intro hz
      have hzX : C z := hz.elim (fun he => he.symm ▸ hx) (fun hzx => hX x hx hzx)
      exact (h z hzX).mpr hz
  · rintro rfl z _
    exact ZFSet.mem_insert_iff

theorem empty_mem_of_omega_mem {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) : C (∅ : ZFSet.{u}) :=
  hX _ hω ZFSet.omega_zero

theorem inductiveFormula_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) (v : Assignment ZFSet.{u} 1) (hv : C (v 0)) :
    inductiveFormula.holds zmem C v ↔ InductiveSet (v 0) := by
  simp only [inductiveFormula, Formula.holds, LocalFormula.predAt_holds,
    LocalFormula.forall_holds, LocalFormula.imp_holds, LocalFormula.unaryAt_holds]
  change ((∃ e, C e ∧
      (emptyFormula.holds zmem C (fun _ => e) ∧ e ∈ v 0)) ∧
    ∀ x, C x → x ∈ v 0 → ∃ s, C s ∧
      (successorGraph.holds zmem C (extend s (fun _ => x)) ∧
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

theorem omegaFormula_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) (v : Assignment ZFSet.{u} 1) (hv : C (v 0)) :
    omegaFormula.holds zmem C v ↔ v 0 = ZFSet.omega := by
  simp only [omegaFormula, Formula.holds, LocalFormula.forall_holds,
    LocalFormula.imp_holds, LocalFormula.predAt_holds]
  rw [inductiveFormula_local hX hω v hv]
  change (InductiveSet (v 0) ∧ ∀ A, C A →
    inductiveFormula.holds zmem C (fun _ => A) →
    ∀ z, C z → z ∈ v 0 → z ∈ A) ↔ v 0 = ZFSet.omega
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

theorem finiteFormula_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) (v : Assignment ZFSet.{u} 1) :
    finiteFormula.holds zmem C v ↔ Finite (v 0) := by
  simp only [finiteFormula, Formula.holds, LocalFormula.predAt_holds]
  change (∃ w, C w ∧
    (omegaFormula.holds zmem C (fun _ => w) ∧ v 0 ∈ w)) ↔ Finite (v 0)
  constructor
  · rintro ⟨w, hwX, hw, hxw⟩
    have hwω := (omegaFormula_local hX hω (fun _ => w) hwX).mp hw
    exact (finite_iff_mem_omega (v 0)).mpr (hwω ▸ hxw)
  · intro hx
    exact ⟨ZFSet.omega, hω,
      (omegaFormula_local hX hω (fun _ => ZFSet.omega) hω).mpr rfl,
      (finite_iff_mem_omega (v 0)).mp hx⟩

theorem shiftGraph_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {x y : ZFSet.{u}} (hx : C x) (hy : C y) :
    shiftGraph.holds zmem C (extend y (fun _ : Fin 1 => x)) ↔
      y = shift x := by
  simp only [shiftGraph, LocalFormula.or_holds, Formula.holds,
    LocalFormula.predAt_holds, LocalFormula.unaryAt_holds]
  rw [finiteFormula_local hX hω]
  change (Finite x ∧ successorGraph.holds zmem C
    (extend y (fun _ : Fin 1 => x)) ∨ ¬ Finite x ∧ y = x) ↔ y = shift x
  rw [successorGraph_local hX hx hy]
  classical
  by_cases hf : Finite x
  · simp only [hf, shift_of_finite hf, true_and, not_true_eq_false, false_and, or_false]
  · simp only [hf, shift_of_nonfinite hf, false_and, not_false_eq_true, true_and, false_or]

theorem tag0_subset_of_transitive {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {x : ZFSet.{u}} (hx : C x) : ∀ ⦃z⦄, z ∈ tag0 x → C z := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := ZFSet.mem_image.mp hz
  classical
  by_cases hf : Finite y
  · exact hX _ hω ((finite_iff_mem_omega (shift y)).mp (shift_finite hf))
  · rw [shift_of_nonfinite hf]
    exact hX _ hx hy

theorem tag1_subset_of_transitive {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {x : ZFSet.{u}} (hx : C x) : ∀ ⦃z⦄, z ∈ tag1 x → C z := by
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
  · exact empty_mem_of_omega_mem hX hω
  · exact tag0_subset_of_transitive hX hω hx hz

theorem tag0Body_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {x z : ZFSet.{u}} (hx : C x) (hz : C z) :
    tag0Body.holds zmem C (extend z (fun _ : Fin 1 => x)) ↔
      z ∈ tag0 x := by
  simp only [tag0Body, Formula.holds, LocalFormula.unaryAt_holds]
  change (∃ y, C y ∧ (y ∈ x ∧
    shiftGraph.holds zmem C (extend z (fun _ => y)))) ↔ z ∈ tag0 x
  constructor
  · rintro ⟨y, hyX, hyx, hy⟩
    exact ZFSet.mem_image.mpr ⟨y, hyx, ((shiftGraph_local hX hω hyX hz).mp hy).symm⟩
  · intro h
    obtain ⟨y, hyx, hyz⟩ := ZFSet.mem_image.mp h
    have hyX := hX x hx hyx
    exact ⟨y, hyX, hyx, (shiftGraph_local hX hω hyX hz).mpr hyz.symm⟩

theorem tag0Graph_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {x y : ZFSet.{u}} (hx : C x) (hy : C y) :
    tag0Graph.holds zmem C (extend y (fun _ : Fin 1 => x)) ↔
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

theorem tag1Body_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {x z : ZFSet.{u}} (hx : C x) (hz : C z) :
    tag1Body.holds zmem C (extend z (fun _ : Fin 1 => x)) ↔
      z ∈ tag1 x := by
  simp only [tag1Body, LocalFormula.or_holds, LocalFormula.predAt_holds]
  rw [emptyFormula_local hX _ hz, tag0Body_local hX hω hx hz]
  exact ZFSet.mem_insert_iff.symm

theorem tag1Graph_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {x y : ZFSet.{u}} (hx : C x) (hy : C y) :
    tag1Graph.holds zmem C (extend y (fun _ : Fin 1 => x)) ↔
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

theorem pairBody_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {a b z : ZFSet.{u}}
    (ha : C a) (hb : C b) (hz : C z) :
    pairBody.holds zmem C
      (extend z (extend a (fun _ : Fin 1 => b))) ↔ z ∈ pair a b := by
  simp only [pairBody, LocalFormula.or_holds, Formula.holds, LocalFormula.unaryAt_holds]
  change ((∃ x, C x ∧ (x ∈ a ∧
      tag0Graph.holds zmem C (extend z (fun _ => x)))) ∨
    (∃ y, C y ∧ (y ∈ b ∧
      tag1Graph.holds zmem C (extend z (fun _ => y))))) ↔ z ∈ pair a b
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
theorem pairGraph_local {C : ZFSet.{u} → Prop} (hX : ∀ x, C x → ∀ {z}, z ∈ x → C z)
    (hω : C ZFSet.omega) {a b y : ZFSet.{u}}
    (ha : C a) (hb : C b) (hy : C y) (hsupport : ∀ ⦃z⦄, z ∈ pair a b → C z) :
    pairGraph.holds zmem C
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

theorem pairGraph_relational {a b y : ZFSet.{u}}
    (ha : RelationalUniverse a) (hb : RelationalUniverse b) (hy : RelationalUniverse y) :
    pairGraph.holds zmem RelationalUniverse
      (extend y (extend a (fun _ : Fin 1 => b))) ↔ y = pair a b := by
  apply pairGraph_local (fun _ hx _ hz => relationalUniverse_transitive hx hz)
    RelationalReflection.omega_mem_relationalUniverse ha hb hy
  have hp : RelationalUniverse (pair a b) :=
    StageClosure.global_point_pair qrHierarchy (hierarchy_directed qrOps rfl) ha hb
  intro z hz
  exact relationalUniverse_transitive hp hz

end OperationalUniverses.ConcreteZF.QR.ClassLocal
