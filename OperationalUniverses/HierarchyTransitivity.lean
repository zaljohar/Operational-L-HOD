import OperationalUniverses.StageClosure
import OperationalUniverses.Hereditary

/-!
# Hereditary preservation of the actual generation rules

This file derives transitivity of the global stage union.  Transitivity is
not a hypothesis.  The ingredients are explicit support laws for the set
operations, hereditary preservation/decoding of the chosen pair coding, and
well-founded earlier origins for stage elements.

The pair-coding hypotheses are the conclusions supplied by the separate
Quine--Rosser hereditary argument.  The earlier-origin property is the
property obtained from the empty initial stage and the successor/limit
recursion.  This file does not instantiate an ambient ZF model or a concrete
ordinal recursion.
-/

namespace OperationalUniverses.HierarchyTransitivity

open OperationalUniverses.StageClosure
open OperationalUniverses.Hereditary

universe u v

/-- Necessary membership support laws.  Relational composition is
left-to-right.  `domain_mem` gives the exact primitive domain semantics. -/
structure SupportLaws {U : Type u} (ops : SetOps U) : Prop where
  empty_support : ∀ {z}, ops.mem z ops.empty → False
  singleton_support : ∀ {z a}, ops.mem z (ops.singleton a) → z = a
  unionSet_support : ∀ {z a}, ops.mem z (ops.unionSet a) →
    ∃ y, ops.mem y a ∧ ops.mem z y
  binaryUnion_support : ∀ {z a b}, ops.mem z (ops.binaryUnion a b) →
    ops.mem z a ∨ ops.mem z b
  intersection_support : ∀ {z a b}, ops.mem z (ops.intersection a b) → ops.mem z a
  difference_support : ∀ {z a b}, ops.mem z (ops.difference a b) → ops.mem z a
  product_support : ∀ {z a b}, ops.mem z (ops.product a b) →
    ∃ x y, ops.mem x a ∧ ops.mem y b ∧ z = ops.pair x y
  domain_mem : ∀ {a r}, ops.mem a (ops.domain r) ↔ ∃ b, ops.mem (ops.pair a b) r
  converse_support : ∀ {z r}, ops.mem z (ops.converse r) →
    ∃ a b, ops.mem (ops.pair a b) r ∧ z = ops.pair b a
  compose_support : ∀ {z r s}, ops.mem z (ops.compose r s) →
    ∃ a b c, ops.mem (ops.pair a b) r ∧ ops.mem (ops.pair b c) s ∧
      z = ops.pair a c
  diag_support : ∀ {z X}, ops.mem z (ops.diag X) →
    ∃ a, ops.mem a X ∧ z = ops.pair a a
  membershipRel_support : ∀ {z X}, ops.mem z (ops.membershipRel X) →
    ∃ a b, ops.mem a X ∧ ops.mem b X ∧ z = ops.pair a b
  intersectionRel_support : ∀ {z X}, ops.mem z (ops.intersectionRel X) →
    ∃ a b, ops.mem a X ∧ ops.mem b X ∧ z = ops.pair a b
  proj1_support : ∀ {z X}, ops.mem z (ops.proj1 X) →
    ∃ a b, ops.mem a X ∧ ops.mem b X ∧ z = ops.pair (ops.pair a b) a
  proj2_support : ∀ {z X}, ops.mem z (ops.proj2 X) →
    ∃ a b, ops.mem a X ∧ ops.mem b X ∧ z = ops.pair (ops.pair a b) b

/-- Every actual finite-generation constructor preserves hereditary
membership, provided initial elements are hereditary and generated outputs
belong to `C`.  This does not assume that `C` is transitive. -/
theorem generated_hereditary {U : Type u} {ops : SetOps U}
    (laws : SupportLaws ops) {C : U → Prop} {X : U}
    (pairHer : ∀ {a b}, Her ops.mem C a → Her ops.mem C b →
      Her ops.mem C (ops.pair a b))
    (decodeHer : ∀ {a b}, Her ops.mem C (ops.pair a b) →
      Her ops.mem C a ∧ Her ops.mem C b)
    (hX : ∀ x, ops.mem x X → Her ops.mem C x)
    (hgenerated : ∀ y, RelGenerated ops X y → C y)
    {y : U} (hy : RelGenerated ops X y) : Her ops.mem C y := by
  have build : ∀ {z}, RelGenerated ops X z →
      (∀ w, ops.mem w z → Her ops.mem C w) → Her ops.mem C z := by
    intro z hz hchildren
    exact (her_iff_self_and_children z).mpr ⟨hgenerated z hz, hchildren⟩
  induction hy with
  | empty =>
    apply build RelGenerated.empty
    intro z hz
    exact False.elim (laws.empty_support hz)
  | singleton hx =>
    apply build (RelGenerated.singleton hx)
    intro z hz
    have heq := laws.singleton_support hz
    cases heq
    exact hX _ hx
  | diag =>
    apply build RelGenerated.diag
    intro z hz
    obtain ⟨a, ha, rfl⟩ := laws.diag_support hz
    exact pairHer (hX a ha) (hX a ha)
  | membershipRel =>
    apply build RelGenerated.membershipRel
    intro z hz
    obtain ⟨a, b, ha, hb, rfl⟩ := laws.membershipRel_support hz
    exact pairHer (hX a ha) (hX b hb)
  | intersectionRel =>
    apply build RelGenerated.intersectionRel
    intro z hz
    obtain ⟨a, b, ha, hb, rfl⟩ := laws.intersectionRel_support hz
    exact pairHer (hX a ha) (hX b hb)
  | proj1 =>
    apply build RelGenerated.proj1
    intro z hz
    obtain ⟨a, b, ha, hb, rfl⟩ := laws.proj1_support hz
    exact pairHer (pairHer (hX a ha) (hX b hb)) (hX a ha)
  | proj2 =>
    apply build RelGenerated.proj2
    intro z hz
    obtain ⟨a, b, ha, hb, rfl⟩ := laws.proj2_support hz
    exact pairHer (pairHer (hX a ha) (hX b hb)) (hX b hb)
  | binaryUnion ha hb iha ihb =>
    apply build (RelGenerated.binaryUnion ha hb)
    intro z hz
    cases laws.binaryUnion_support hz with
    | inl h => exact her_child iha h
    | inr h => exact her_child ihb h
  | intersection ha hb iha _ =>
    apply build (RelGenerated.intersection ha hb)
    intro z hz
    exact her_child iha (laws.intersection_support hz)
  | difference ha hb iha _ =>
    apply build (RelGenerated.difference ha hb)
    intro z hz
    exact her_child iha (laws.difference_support hz)
  | unionSet ha iha =>
    apply build (RelGenerated.unionSet ha)
    intro z hz
    obtain ⟨w, hw, hzw⟩ := laws.unionSet_support hz
    exact her_child (her_child iha hw) hzw
  | product ha hb iha ihb =>
    apply build (RelGenerated.product ha hb)
    intro z hz
    obtain ⟨a, b, hma, hmb, rfl⟩ := laws.product_support hz
    exact pairHer (her_child iha hma) (her_child ihb hmb)
  | domain ha iha =>
    apply build (RelGenerated.domain ha)
    intro z hz
    obtain ⟨b, hpair⟩ := laws.domain_mem.mp hz
    exact (decodeHer (her_child iha hpair)).1
  | converse ha iha =>
    apply build (RelGenerated.converse ha)
    intro z hz
    obtain ⟨a, b, hpair, rfl⟩ := laws.converse_support hz
    obtain ⟨ha', hb'⟩ := decodeHer (her_child iha hpair)
    exact pairHer hb' ha'
  | compose ha hb iha ihb =>
    apply build (RelGenerated.compose ha hb)
    intro z hz
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := laws.compose_support hz
    exact pairHer (decodeHer (her_child iha hab)).1
      (decodeHer (her_child ihb hbc)).2
  | singletonLift ha hpair hsub _ =>
    apply build (RelGenerated.singletonLift ha hpair hsub)
    intro z hz
    exact hX z (hsub z hz)

/-- Every stage element arises by finite generation over a strictly earlier
stage.  Empty initial stages and limit unions satisfy this property in the
intended transfinite recursion. -/
def EarlierOrigins {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (lt : I → I → Prop) : Prop :=
  ∀ i x, ops.mem x (H.stage i) →
    ∃ j, lt j i ∧ RelGenerated ops (H.stage j) x

/-- Well-founded induction on origins, followed by induction on finite
generation, establishes hereditary membership for every stage element. -/
theorem all_stage_elements_hereditary {U : Type u} {I : Type v}
    {ops : SetOps U} (laws : SupportLaws ops) (H : SuccessorHierarchy ops I)
    (lt : I → I → Prop) (hwf : WellFounded lt)
    (horigins : EarlierOrigins H lt)
    (pairHer : ∀ {a b}, Her ops.mem (Global H) a →
      Her ops.mem (Global H) b → Her ops.mem (Global H) (ops.pair a b))
    (decodeHer : ∀ {a b}, Her ops.mem (Global H) (ops.pair a b) →
      Her ops.mem (Global H) a ∧ Her ops.mem (Global H) b) :
    ∀ i x, ops.mem x (H.stage i) → Her ops.mem (Global H) x := by
  intro i
  induction i using hwf.induction with
  | h i ih =>
    intro x hx
    obtain ⟨j, hji, hgen⟩ := horigins i x hx
    exact generated_hereditary laws pairHer decodeHer
      (fun y hy => ih j hji y hy)
      (fun y hy => ⟨H.succ j, (H.stage_succ j y).mpr hy⟩) hgen

/-- The actual global class is transitive.  Transitivity occurs only in
the conclusion, not among the assumptions. -/
theorem global_transitive {U : Type u} {I : Type v}
    {ops : SetOps U} (laws : SupportLaws ops) (H : SuccessorHierarchy ops I)
    (lt : I → I → Prop) (hwf : WellFounded lt)
    (horigins : EarlierOrigins H lt)
    (pairHer : ∀ {a b}, Her ops.mem (Global H) a →
      Her ops.mem (Global H) b → Her ops.mem (Global H) (ops.pair a b))
    (decodeHer : ∀ {a b}, Her ops.mem (Global H) (ops.pair a b) →
      Her ops.mem (Global H) a ∧ Her ops.mem (Global H) b) :
    TransitiveClass ops.mem (Global H) := by
  intro x y hx hy
  obtain ⟨i, hi⟩ := hx
  have hher := all_stage_elements_hereditary laws H lt hwf horigins
    pairHer decodeHer i x hi
  exact her_self (her_child hher hy)

end OperationalUniverses.HierarchyTransitivity
