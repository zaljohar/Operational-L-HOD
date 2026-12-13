import Std

/-!
# Hereditary extraction from a class of objects

This file proves the structural facts used in passing from OD to HOD.  The
membership relation is an arbitrary relation on a type; no set-theoretic axioms
are assumed.  `Reach mem x y` means that `y` is reached from `x` by finitely many
descending membership steps, including zero steps.

The identification of an operational class with OD is an explicit hypothesis
of `operationalHereditary_eq_hod`.  This file does not assert that operational
completeness or reflection has been formalized.

The stage-union result isolates the required bounding property of the stage
indices.  Its proof chooses a stage for each reachable object and then uses
one upper bound for that family of indices.
-/

namespace OperationalUniverses.Hereditary

universe u v

abbrev Pred (U : Type u) := U → Prop

def Subset {U : Type u} (A B : Pred U) : Prop :=
  ∀ ⦃x⦄, A x → B x

def TransitiveClass {U : Type u} (mem : U → U → Prop)
    (C : Pred U) : Prop :=
  ∀ ⦃x y⦄, C x → mem y x → C y

/-- Reflexive finite descent through the membership relation. -/
inductive Reach {U : Type u} (mem : U → U → Prop) : U → U → Prop where
  | refl (x : U) : Reach mem x x
  | step {x y z : U} : mem y x → Reach mem y z → Reach mem x z

variable {U : Type u} {mem : U → U → Prop}

theorem reach_of_mem {x y : U} (h : mem y x) : Reach mem x y :=
  .step h (.refl y)

theorem reach_trans {x y z : U}
    (hxy : Reach mem x y) (hyz : Reach mem y z) : Reach mem x z := by
  induction hxy with
  | refl => exact hyz
  | step hedge _ ih => exact Reach.step hedge (ih hyz)

/-- An object is hereditary in `C` when it and all its finite descendants lie
in `C`.  This is the class-level version of `tc({x}) ⊆ C`. -/
def Her (mem : U → U → Prop) (C : Pred U) : Pred U :=
  fun x => ∀ y, Reach mem x y → C y

variable {A B C D : Pred U}

theorem her_self {x : U} (hx : Her mem C x) : C x :=
  hx x (.refl x)

theorem her_descendant {x y : U} (hx : Her mem C x)
    (hxy : Reach mem x y) : Her mem C y := by
  intro z hyz
  exact hx z (reach_trans hxy hyz)

theorem her_child {x y : U} (hx : Her mem C x)
    (h : mem y x) : Her mem C y :=
  her_descendant hx (reach_of_mem h)

theorem her_iff_self_and_children (x : U) :
    Her mem C x ↔ C x ∧ ∀ y, mem y x → Her mem C y := by
  constructor
  · intro hx
    exact ⟨her_self hx, fun _ h => her_child hx h⟩
  · intro h y hxy
    cases hxy with
    | refl => exact h.1
    | step hedge hrest => exact h.2 _ hedge _ hrest

theorem her_subset : Subset (Her mem C) C := by
  intro x hx
  exact her_self hx

theorem her_transitive : TransitiveClass mem (Her mem C) := by
  intro x y hx hxy
  exact her_child hx hxy

theorem transitive_reach (hC : TransitiveClass mem C)
    {x y : U} (hxy : Reach mem x y) : C x → C y := by
  induction hxy with
  | refl => intro hx; exact hx
  | step hedge _ ih =>
    intro hx
    exact ih (hC hx hedge)

theorem subset_her_of_transitive (hDC : Subset D C)
    (hD : TransitiveClass mem D) : Subset D (Her mem C) := by
  intro x hx y hxy
  exact hDC (transitive_reach hD hxy hx)

/-- `Her C` is the largest transitive subclass of `C`. -/
theorem greatest_transitive_subclass (mem : U → U → Prop) (C : Pred U) :
    Subset (Her mem C) C ∧
      TransitiveClass mem (Her mem C) ∧
      ∀ D : Pred U, Subset D C →
        TransitiveClass mem D → Subset D (Her mem C) := by
  exact ⟨her_subset, her_transitive,
    fun _ hDC hD => subset_her_of_transitive hDC hD⟩

theorem her_mono (hAB : Subset A B) :
    Subset (Her mem A) (Her mem B) := by
  intro x hx y hxy
  exact hAB (hx y hxy)

theorem her_eq_self (hC : TransitiveClass mem C) : Her mem C = C := by
  funext x
  apply propext
  constructor
  · exact her_self
  · intro hx y hxy
    exact transitive_reach hC hxy hx

theorem her_idempotent (mem : U → U → Prop) (C : Pred U) :
    Her mem (Her mem C) = Her mem C :=
  her_eq_self her_transitive

/-- `HOD` here is hereditary membership in the supplied predicate `OD`.
No interpretation of `OD` as ordinal definability is assumed in this file. -/
def HOD (mem : U → U → Prop) (OD : Pred U) : Pred U :=
  Her mem OD

/-- Transport an independently established operational characterization of OD
to its hereditary counterpart.  The hypothesis `hRaw` is essential. -/
theorem operationalHereditary_eq_hod {Raw OD : Pred U}
    (hRaw : Raw = OD) : Her mem Raw = HOD mem OD := by
  cases hRaw
  rfl

def StageUnion {I : Type v} (stage : I → Pred U) : Pred U :=
  fun x => ∃ i, stage i x

/-- Hereditary extraction always maps a union of hereditary stages into the
hereditary part of the union.  The reverse inclusion needs a stage bound. -/
theorem union_her_subset_her_union {I : Type v} (stage : I → Pred U) :
    Subset (StageUnion (fun i => Her mem (stage i)))
      (Her mem (StageUnion stage)) := by
  intro x hx
  cases hx with
  | intro i hi =>
    intro y hxy
    exact ⟨i, hi y hxy⟩

/-- Monotonicity of a family relative to the supplied order relation. -/
def StageMonotone {I : Type v} (le : I → I → Prop)
    (stage : I → Pred U) : Prop :=
  ∀ ⦃i j⦄, le i j → Subset (stage i) (stage j)

theorem hereditary_stages_monotone {I : Type v}
    {le : I → I → Prop} {stage : I → Pred U}
    (hmono : StageMonotone le stage) :
    StageMonotone le (fun i => Her mem (stage i)) := by
  intro i j hij
  exact her_mono (hmono hij)

theorem union_hereditary_stages_transitive {I : Type v}
    (stage : I → Pred U) :
    TransitiveClass mem (StageUnion (fun i => Her mem (stage i))) := by
  intro x y hx hxy
  cases hx with
  | intro i hi => exact ⟨i, her_child hi hxy⟩

/-- Every family of stage indices indexed by the descendants of one object
has an upper bound.  In the intended set-theoretic application this is the
set-sized stage-bounding argument, not a new comprehension principle. -/
def ReachIndexBounded {I : Type v} (mem : U → U → Prop)
    (le : I → I → Prop) : Prop :=
  ∀ x : U, ∀ f : {y : U // Reach mem x y} → I,
    ∃ i : I, ∀ y, le (f y) i

theorem her_union_subset_union_her {I : Type v}
    {le : I → I → Prop} {stage : I → Pred U}
    (hmono : StageMonotone le stage)
    (hbounded : ReachIndexBounded mem le) :
    Subset (Her mem (StageUnion stage))
      (StageUnion (fun i => Her mem (stage i))) := by
  classical
  intro x hx
  let f : {y : U // Reach mem x y} → I :=
    fun y => Classical.choose (hx y.val y.property)
  have hf : ∀ y : {y : U // Reach mem x y}, stage (f y) y.val := by
    intro y
    exact Classical.choose_spec (hx y.val y.property)
  obtain ⟨i, hi⟩ := hbounded x f
  refine ⟨i, ?_⟩
  intro y hxy
  exact hmono (hi ⟨y, hxy⟩) (hf ⟨y, hxy⟩)

/-- A cumulative family with set-sized bounds commutes with hereditary
extraction when the union is taken over all its stages. -/
theorem her_union_eq_union_her {I : Type v}
    {le : I → I → Prop} {stage : I → Pred U}
    (hmono : StageMonotone le stage)
    (hbounded : ReachIndexBounded mem le) :
    Her mem (StageUnion stage) =
      StageUnion (fun i => Her mem (stage i)) := by
  funext x
  apply propext
  exact ⟨fun hx => her_union_subset_union_her hmono hbounded hx,
    fun hx => union_her_subset_her_union stage hx⟩

/-- If the raw stages exhaust OD, their hereditary stages exhaust HOD.
The completeness hypothesis and the index-bound hypothesis are visible in
the theorem statement. -/
theorem hereditary_stages_exhaust_hod {I : Type v}
    {le : I → I → Prop} {stage : I → Pred U} {OD : Pred U}
    (hmono : StageMonotone le stage)
    (hbounded : ReachIndexBounded mem le)
    (hOD : StageUnion stage = OD) :
    StageUnion (fun i => Her mem (stage i)) = HOD mem OD := by
  rw [← her_union_eq_union_her hmono hbounded, hOD]
  rfl

end OperationalUniverses.Hereditary
