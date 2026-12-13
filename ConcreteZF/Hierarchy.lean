import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.Ordinal.Family
import OperationalUniverses.StageClosure
import OperationalUniverses.HierarchyTransitivity
import OperationalUniverses.LComparison

/-!
# The actual set-sized relational hull and ordinal-indexed hierarchy

The objects here are mathlib's `ZFSet`, and the indices are actual `Ordinal`s.
The relational operations may be supplied by any `SetOps ZFSet` whose
membership is actual membership.  No existence of a generated hull, no
successor hierarchy, and no stage-bounding property is assumed.

Finite operation trees over the small set of members of `X` give a set-sized
container. Separation picks exactly the allowed derivations, retaining the
guard on the singleton-image operation. The ordinal hierarchy is then an
actual transfinite recursion with empty zero stage and union at limits.
-/

noncomputable section
open scoped ZFSet

namespace OperationalUniverses.ConcreteZF

open StageClosure
open Set Order

universe u

inductive SeedSymbol where
  | empty | diag | membership | intersection | proj1 | proj2

inductive UnarySymbol where
  | unionSet | domain | converse | singletonLift

inductive BinarySymbol where
  | union | intersection | difference | product | compose

/-- These trees form a small type whenever their atom type is small.  They
are only a bounding syntax; separation later enforces the guarded rule. -/
inductive RelTerm (A : Type u) : Type u where
  | atom : A → RelTerm A
  | seed : SeedSymbol → RelTerm A
  | unary : UnarySymbol → RelTerm A → RelTerm A
  | binary : BinarySymbol → RelTerm A → RelTerm A → RelTerm A

def evalTerm (ops : SetOps ZFSet.{u}) (X : ZFSet.{u}) :
    RelTerm (Shrink.{u} X) → ZFSet.{u}
  | .atom i => ops.singleton ((equivShrink X).symm i).val
  | .seed .empty => ops.empty
  | .seed .diag => ops.diag X
  | .seed .membership => ops.membershipRel X
  | .seed .intersection => ops.intersectionRel X
  | .seed .proj1 => ops.proj1 X
  | .seed .proj2 => ops.proj2 X
  | .unary .unionSet t => ops.unionSet (evalTerm ops X t)
  | .unary .domain t => ops.domain (evalTerm ops X t)
  | .unary .converse t => ops.converse (evalTerm ops X t)
  | .unary .singletonLift t => ops.singletonLift (evalTerm ops X t)
  | .binary .union s t => ops.binaryUnion (evalTerm ops X s) (evalTerm ops X t)
  | .binary .intersection s t => ops.intersection (evalTerm ops X s) (evalTerm ops X t)
  | .binary .difference s t => ops.difference (evalTerm ops X s) (evalTerm ops X t)
  | .binary .product s t => ops.product (evalTerm ops X s) (evalTerm ops X t)
  | .binary .compose s t => ops.compose (evalTerm ops X s) (evalTerm ops X t)

/-- The full relational hull is an actual set.  The separating predicate
is exactly the original finite derivation predicate, including its guard. -/
def relationalHull (ops : SetOps ZFSet.{u}) (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (RelGenerated ops X) (ZFSet.range (evalTerm ops X))

theorem generated_has_term (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) {X x : ZFSet.{u}}
    (hx : RelGenerated ops X x) :
    ∃ t : RelTerm (Shrink.{u} X), evalTerm ops X t = x := by
  induction hx with
  | empty => exact ⟨.seed .empty, rfl⟩
  | @singleton y hx =>
    have hm : y ∈ X := by simpa only [mem_eq] using hx
    refine ⟨.atom (equivShrink X ⟨y, hm⟩), ?_⟩
    simp only [evalTerm, Equiv.symm_apply_apply]
  | diag => exact ⟨.seed .diag, rfl⟩
  | membershipRel => exact ⟨.seed .membership, rfl⟩
  | intersectionRel => exact ⟨.seed .intersection, rfl⟩
  | proj1 => exact ⟨.seed .proj1, rfl⟩
  | proj2 => exact ⟨.seed .proj2, rfl⟩
  | binaryUnion _ _ ha hb =>
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := hb
    exact ⟨.binary .union s t, rfl⟩
  | intersection _ _ ha hb =>
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := hb
    exact ⟨.binary .intersection s t, rfl⟩
  | difference _ _ ha hb =>
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := hb
    exact ⟨.binary .difference s t, rfl⟩
  | unionSet _ ha =>
    obtain ⟨t, rfl⟩ := ha
    exact ⟨.unary .unionSet t, rfl⟩
  | product _ _ ha hb =>
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := hb
    exact ⟨.binary .product s t, rfl⟩
  | domain _ ha =>
    obtain ⟨t, rfl⟩ := ha
    exact ⟨.unary .domain t, rfl⟩
  | converse _ ha =>
    obtain ⟨t, rfl⟩ := ha
    exact ⟨.unary .converse t, rfl⟩
  | compose _ _ ha hb =>
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := hb
    exact ⟨.binary .compose s t, rfl⟩
  | singletonLift _ _ _ ha =>
    obtain ⟨t, rfl⟩ := ha
    exact ⟨.unary .singletonLift t, rfl⟩

theorem mem_relationalHull (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) (X x : ZFSet.{u}) :
    x ∈ relationalHull ops X ↔ RelGenerated ops X x := by
  rw [relationalHull, ZFSet.mem_sep]
  constructor
  · exact And.right
  · intro h
    exact ⟨ZFSet.mem_range.mpr (generated_has_term ops mem_eq h), h⟩

theorem subset_relationalHull (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) (X : ZFSet.{u}) :
    ∀ x, x ∈ X → x ∈ relationalHull ops X := by
  intro x hx
  apply (mem_relationalHull ops mem_eq X x).mpr
  apply seed_element
  simpa only [mem_eq] using hx

/-- Actual recursion on ordinals, with the specified zero, successor, and
limit clauses.  Ordinal initial segments are small, so every limit is a set. -/
def R (ops : SetOps ZFSet.{u}) (a : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn a ∅ (fun _ X => relationalHull ops X)
    (fun a _ f => ⋃₀ ZFSet.range (fun b : Iio a => f b.val b.property))

@[simp] theorem R_zero (ops : SetOps ZFSet.{u}) : R ops 0 = ∅ := by
  simp only [R, Ordinal.limitRecOn_zero]

@[simp] theorem R_succ (ops : SetOps ZFSet.{u}) (a : Ordinal.{u}) :
    R ops (succ a) = relationalHull ops (R ops a) := by
  simp only [R, Ordinal.limitRecOn_succ]

theorem R_limit (ops : SetOps ZFSet.{u}) (a : Ordinal.{u}) (ha : Order.IsSuccLimit a) :
    R ops a = ⋃₀ ZFSet.range (fun b : Iio a => R ops b.val) := by
  unfold R
  rw [Ordinal.limitRecOn_limit _ _ _ _ ha]

theorem mem_R_limit (ops : SetOps ZFSet.{u}) (a : Ordinal.{u}) (ha : Order.IsSuccLimit a)
    (x : ZFSet.{u}) : x ∈ R ops a ↔ ∃ b < a, x ∈ R ops b := by
  rw [R_limit ops a ha, ZFSet.mem_sUnion]
  simp only [ZFSet.mem_range, Set.mem_range]
  constructor
  · rintro ⟨Y, ⟨b, rfl⟩, hx⟩
    exact ⟨b.val, b.property, hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨R ops b, ⟨⟨b, hb⟩, rfl⟩, hx⟩

theorem R_step_subset (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) (a : Ordinal.{u}) :
    ∀ x, x ∈ R ops a → x ∈ R ops (succ a) := by
  rw [R_succ]
  exact subset_relationalHull ops mem_eq (R ops a)

theorem R_monotone (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) :
    ∀ a b : Ordinal.{u}, a ≤ b → ∀ x, x ∈ R ops a → x ∈ R ops b := by
  intro a b
  induction b using Ordinal.limitRecOn generalizing a with
  | zero =>
    intro hab x hx
    have : a = 0 := le_antisymm hab (bot_le)
    simpa only [this] using hx
  | add_one b ih =>
    intro hab x hx
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact R_step_subset ops mem_eq b x (ih a (lt_succ_iff.mp hlt) x hx)
    · exact hx
  | limit b hb ih =>
    intro hab x hx
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact (mem_R_limit ops b hb x).mpr ⟨a, hlt, hx⟩
    · exact hx

/-- The previously abstract successor-hierarchy interface is now instantiated
by the actual ordinal recursion and actual set-valued hull. -/
def hierarchy (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) :
    SuccessorHierarchy ops Ordinal.{u} where
  stage := R ops
  succ := succ
  stage_succ := by
    intro a x
    rw [mem_eq, R_succ]
    exact mem_relationalHull ops mem_eq (R ops a) x

theorem hierarchy_directed (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) : Directed (hierarchy ops mem_eq) := by
  intro a b
  refine ⟨max a b, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ R ops a := by simpa only [hierarchy, mem_eq] using hx
    simpa only [hierarchy, mem_eq] using
      R_monotone ops mem_eq a (max a b) (le_max_left a b) x hx'
  · intro x hx
    have hx' : x ∈ R ops b := by simpa only [hierarchy, mem_eq] using hx
    simpa only [hierarchy, mem_eq] using
      R_monotone ops mem_eq b (max a b) (le_max_right a b) x hx'

theorem hierarchy_earlierOrigins (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) :
    HierarchyTransitivity.EarlierOrigins (hierarchy ops mem_eq) (· < ·) := by
  intro a x hx
  have hx' : x ∈ R ops a := by simpa only [hierarchy, mem_eq] using hx
  rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl | ⟨b, rfl⟩ | ha
  · exact False.elim (ZFSet.notMem_empty x (by simpa only [R_zero] using hx'))
  · refine ⟨b, lt_succ b, ?_⟩
    rw [R_succ] at hx'
    exact (mem_relationalHull ops mem_eq (R ops b) x).mp hx'
  · obtain ⟨b, hb, hxb⟩ := (mem_R_limit ops a ha x).mp hx'
    refine ⟨b, hb, seed_element ?_⟩
    simpa only [hierarchy, mem_eq] using hxb

/-- A set of members of the global generated class has a common stage.
Its chosen witnessing indices form a small family of actual ordinals; their
supremum is the required bound. -/
theorem hierarchy_stageBounded (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) :
    LComparison.StageBounded (hierarchy ops mem_eq) := by
  classical
  intro A hA
  have witnesses : ∀ x : A, ∃ a : Ordinal.{u}, x.val ∈ R ops a := by
    intro x
    have hx : ops.mem x.val A := by simpa only [mem_eq] using! x.property
    obtain ⟨a, ha⟩ := hA x.val hx
    exact ⟨a, by simpa only [hierarchy, mem_eq] using ha⟩
  choose f hf using witnesses
  refine ⟨iSup f, ?_⟩
  intro x hx
  have hxm : x ∈ A := by simpa only [mem_eq] using hx
  have hbound := R_monotone ops mem_eq (f ⟨x, hxm⟩) (iSup f)
    (Ordinal.le_iSup f ⟨x, hxm⟩) x (hf ⟨x, hxm⟩)
  simpa only [hierarchy, mem_eq] using hbound

/-- Almost universality is now a theorem of the concrete ordinal hierarchy,
with no independent stage-bound or Replacement hypothesis. -/
theorem hierarchy_almostUniversal (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y) :
    LComparison.AlmostUniversal ops (Global (hierarchy ops mem_eq)) :=
  LComparison.almostUniversal_of_stageBounded
    (hierarchy ops mem_eq) (hierarchy_stageBounded ops mem_eq)

/-- Every finite von Neumann ordinal occurs in the hierarchy. The sequence
is specified by its ordinary zero/successor equations, so this lemma applies
directly to the concrete `QR.natSet` used by the QR implementation. -/
theorem hierarchy_contains_nat_rec (ops : SetOps ZFSet.{u})
    (mem_eq : ops.mem = fun x y => x ∈ y)
    (empty_eq : ops.empty = ∅)
    (singleton_eq : ∀ x, ops.singleton x = {x})
    (binaryUnion_eq : ∀ x y, ops.binaryUnion x y = x ∪ y)
    (natSet : Nat → ZFSet.{u}) (nat_zero : natSet 0 = ∅)
    (nat_succ : ∀ n, natSet (n + 1) = insert (natSet n) (natSet n)) :
    ∀ n, Global (hierarchy ops mem_eq) (natSet n) := by
  intro n
  induction n with
  | zero =>
    rw [nat_zero, ← empty_eq]
    exact global_empty (hierarchy ops mem_eq) ⟨0⟩
  | succ n ih =>
    have hg := global_binaryUnion (hierarchy ops mem_eq)
      (hierarchy_directed ops mem_eq) ih (global_singleton (hierarchy ops mem_eq) ih)
    have heq : ops.binaryUnion (natSet n) (ops.singleton (natSet n)) =
        insert (natSet n) (natSet n) := by
      rw [binaryUnion_eq, singleton_eq]
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_insert_iff]
      exact or_comm
    simpa only [nat_succ, heq] using hg

end OperationalUniverses.ConcreteZF
