import OperationalUniverses.Closure
import OperationalUniverses.StageClosure
import OperationalUniverses.OrdinalDefinability

/-!
# A specific finite signature for ordinal-parameter relational naming

This signature uses seven of the operations from the question.  Local seeds
are the domain object itself, the empty set, its membership and two projection
relations, and the singletons of the designated ordinal elements of the domain.
In particular, arbitrary domain-element singletons are not seeds.

The intended domains are the actual V_theta for infinite limit theta.  This
file defines the algebraic construction and proves its closure rules; it does
not define V_theta or prove the ordinal definability of the seeds.
-/

namespace OperationalUniverses.RelationalSignature

open StageClosure

universe u v

inductive Symbol where
  | intersection
  | difference
  | product
  | domain
  | converse
  | compose
  | unionSet

abbrev arity : Symbol → Nat
  | .intersection | .difference | .product | .compose => 2
  | .domain | .converse | .unionSet => 1

def eval {U : Type u} (ops : SetOps U) :
    (s : Symbol) → (Fin (arity s) → U) → U
  | .intersection, a => ops.intersection (a 0) (a 1)
  | .difference, a => ops.difference (a 0) (a 1)
  | .product, a => ops.product (a 0) (a 1)
  | .domain, a => ops.domain (a 0)
  | .converse, a => ops.converse (a 0)
  | .compose, a => ops.compose (a 0) (a 1)
  | .unionSet, a => ops.unionSet (a 0)

abbrev signature {U : Type u} (ops : SetOps U) : Signature U where
  Symbol := Symbol
  arity := arity
  eval := eval ops

inductive Seed {U : Type u} (ops : SetOps U) (isOrdinal : U → Prop)
    (X : U) : U → Prop
  | domain : Seed ops isOrdinal X X
  | empty : Seed ops isOrdinal X ops.empty
  | membership : Seed ops isOrdinal X (ops.membershipRel X)
  | proj1 : Seed ops isOrdinal X (ops.proj1 X)
  | proj2 : Seed ops isOrdinal X (ops.proj2 X)
  | ordinalSingleton {x} : isOrdinal x → ops.mem x X →
      Seed ops isOrdinal X (ops.singleton x)

abbrev Local {U : Type u} (ops : SetOps U) (isOrdinal : U → Prop) (X : U) :
    U → Prop := Generated (signature ops) (Seed ops isOrdinal X)

/-- Object-level closure used to connect this fixed signature to the binary
representation theorem.  These are operation laws, not an OD assertion. -/
structure PrimitiveClosed {U : Type u} (ops : SetOps U) (C : U → Prop) : Prop where
  intersection : ∀ {a b}, C a → C b → C (ops.intersection a b)
  difference : ∀ {a b}, C a → C b → C (ops.difference a b)
  product : ∀ {a b}, C a → C b → C (ops.product a b)
  domain : ∀ {a}, C a → C (ops.domain a)
  converse : ∀ {a}, C a → C (ops.converse a)
  compose : ∀ {a b}, C a → C b → C (ops.compose a b)
  unionSet : ∀ {a}, C a → C (ops.unionSet a)

theorem primitiveClosed_iff_closed {U : Type u} (ops : SetOps U) (C : U → Prop) :
    PrimitiveClosed ops C ↔ Closed (signature ops) C := by
  constructor
  · intro h s a ha
    cases s with
    | intersection => exact h.intersection (ha 0) (ha 1)
    | difference => exact h.difference (ha 0) (ha 1)
    | product => exact h.product (ha 0) (ha 1)
    | domain => exact h.domain (ha 0)
    | converse => exact h.converse (ha 0)
    | compose => exact h.compose (ha 0) (ha 1)
    | unionSet => exact h.unionSet (ha 0)
  · intro h
    have bin (f : U → U → U) (s : Symbol) (hs : arity s = 2)
        (he : ∀ a b, eval ops s (fun i => Fin.cases a (fun _ => b) (Fin.cast hs i)) = f a b)
        {a b : U} (ha : C a) (hb : C b) : C (f a b) := by
      rw [← he a b]
      apply h s
      intro i
      exact Fin.cases ha (fun _ => hb) (Fin.cast hs i)
    have un (f : U → U) (s : Symbol)
        (he : ∀ a, eval ops s (fun _ => a) = f a)
        {a : U} (ha : C a) : C (f a) := by
      rw [← he a]
      exact h s (fun _ => a) (fun _ => ha)
    exact {
      intersection := bin ops.intersection .intersection rfl (fun _ _ => rfl)
      difference := bin ops.difference .difference rfl (fun _ _ => rfl)
      product := bin ops.product .product rfl (fun _ _ => rfl)
      domain := un ops.domain .domain (fun _ => rfl)
      converse := un ops.converse .converse (fun _ => rfl)
      compose := bin ops.compose .compose rfl (fun _ _ => rfl)
      unionSet := un ops.unionSet .unionSet (fun _ => rfl) }

theorem local_primitiveClosed {U : Type u} (ops : SetOps U)
    (isOrdinal : U → Prop) (X : U) : PrimitiveClosed ops (Local ops isOrdinal X) :=
  (primitiveClosed_iff_closed ops _).mpr (generated_closed _ _)

theorem local_domain {U : Type u} (ops : SetOps U) (isOrdinal : U → Prop) (X : U) :
    Local ops isOrdinal X X := Generated.basic Seed.domain

theorem local_empty {U : Type u} (ops : SetOps U) (isOrdinal : U → Prop) (X : U) :
    Local ops isOrdinal X ops.empty := Generated.basic Seed.empty

theorem local_membership {U : Type u} (ops : SetOps U) (isOrdinal : U → Prop) (X : U) :
    Local ops isOrdinal X (ops.membershipRel X) := Generated.basic Seed.membership

theorem local_proj1 {U : Type u} (ops : SetOps U) (isOrdinal : U → Prop) (X : U) :
    Local ops isOrdinal X (ops.proj1 X) := Generated.basic Seed.proj1

theorem local_proj2 {U : Type u} (ops : SetOps U) (isOrdinal : U → Prop) (X : U) :
    Local ops isOrdinal X (ops.proj2 X) := Generated.basic Seed.proj2

theorem local_ordinalSingleton {U : Type u} {ops : SetOps U}
    {isOrdinal : U → Prop} {X x : U} (ho : isOrdinal x) (hx : ops.mem x X) :
    Local ops isOrdinal X (ops.singleton x) :=
  Generated.basic (Seed.ordinalSingleton ho hx)

theorem generated_union_closed {U : Type u} {I : Type v} (ops : SetOps U)
    (isOrdinal : U → Prop) (domainObjects : I → U) :
    OrdinalDefinability.GeneratedUnionClosed (signature ops)
      (fun i => Seed ops isOrdinal (domainObjects i)) ops.unionSet := by
  intro i x hx
  exact (local_primitiveClosed ops isOrdinal (domainObjects i)).unionSet hx

/-- Every operation in this smaller naming algebra is already an operation
of the question's original rP closure.  This comparison does not identify
the two seed policies. -/
theorem local_subset_original {U : Type u} (ops : SetOps U)
    (isOrdinal : U → Prop) (X x : U) :
    Local ops isOrdinal X x → RelGenerated ops X x := by
  apply generated_le
  · intro y hy
    cases hy with
    | domain => exact base_set ops X
    | empty => exact RelGenerated.empty
    | membership => exact RelGenerated.membershipRel
    | proj1 => exact RelGenerated.proj1
    | proj2 => exact RelGenerated.proj2
    | ordinalSingleton _ hx => exact RelGenerated.singleton hx
  · exact (primitiveClosed_iff_closed ops _).mp {
      intersection := RelGenerated.intersection
      difference := RelGenerated.difference
      product := RelGenerated.product
      domain := RelGenerated.domain
      converse := RelGenerated.converse
      compose := RelGenerated.compose
      unionSet := RelGenerated.unionSet }

end OperationalUniverses.RelationalSignature
