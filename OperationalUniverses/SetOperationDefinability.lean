import OperationalUniverses.DefinableNaming

/-!
# First-order graphs for the actual set operations

The formulas in this file are explicitly built from equality, membership,
conjunction, negation, and existential quantification.  A first-order graph
for the chosen pair coding is the only coding-definability input.  All seven
operational graph formulas and the seed-function graph formulas are derived
from their membership semantics and extensionality.
-/

namespace OperationalUniverses.SetOperationDefinability

open FormulaCompiler
open StageClosure
open BinaryODBridge
open DefinableClosure
open DefinableNaming

universe u

def iffFormula {n : Nat} (p q : Formula n) : Formula n :=
  .conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p)))

def forallFormula {n : Nat} (p : Formula (n + 1)) : Formula n :=
  .neg (.existsFirst (.neg p))

theorem iffFormula_holds {U : Type u} (mem : U → U → Prop)
    {n : Nat} (p q : Formula n) (v : Assignment U n) :
    (iffFormula p q).holds mem (fun _ => True) v ↔
      (p.holds mem (fun _ => True) v ↔ q.holds mem (fun _ => True) v) := by
  classical
  by_cases hp : p.holds mem (fun _ => True) v <;>
    by_cases hq : q.holds mem (fun _ => True) v <;>
    simp only [iffFormula, Formula.holds, hp, hq, not_true_eq_false,
      not_false_eq_true, and_true, and_false, true_and, false_and, iff_self,
      iff_false, iff_true]

theorem forallFormula_holds {U : Type u} (mem : U → U → Prop)
    {n : Nat} (p : Formula (n + 1)) (v : Assignment U n) :
    (forallFormula p).holds mem (fun _ => True) v ↔
      ∀ z, p.holds mem (fun _ => True) (extend z v) := by
  classical
  simp only [forallFormula, Formula.holds, true_and, not_exists]
  constructor
  · intro h z
    exact Classical.byContradiction (h z)
  · intro h z hn
    exact hn (h z)

def skipOutput {n : Nat} : Fin (n + 1) → Fin ((n + 1) + 1) :=
  Fin.cases 0 (fun i => i.succ.succ)

theorem skipOutput_assignment {U : Type u} {n : Nat}
    (a : Assignment U n) (y z : U) :
    (fun i => extend z (extend y a) (skipOutput i)) = extend z a := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- A formula characterizing the output by its exact members. -/
def comprehensionGraph {n : Nat} (body : Formula (n + 1)) : Formula (n + 1) :=
  forallFormula (iffFormula (.member 0 1) (rename skipOutput body))

theorem comprehensionGraph_holds {U : Type u} (mem : U → U → Prop)
    {n : Nat} (body : Formula (n + 1)) (a : Assignment U n) (y : U) :
    (comprehensionGraph body).holds mem (fun _ => True) (extend y a) ↔
      ∀ z, mem z y ↔ body.holds mem (fun _ => True) (extend z a) := by
  simp only [comprehensionGraph, forallFormula_holds, iffFormula_holds,
    rename_holds, skipOutput_assignment, Formula.holds, extend_zero, extend_succ]
  rfl

/-- Extensionality converts an explicitly defined membership predicate into
a unique first-order graph for the corresponding actual set operation. -/
theorem definable_of_membership {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) {n : Nat} (f : Assignment U n → U)
    (body : Formula (n + 1))
    (hspec : ∀ a z, body.holds ops.mem (fun _ => True) (extend z a) ↔
      ops.mem z (f a)) : FirstOrderDefinable ops.mem f := by
  refine ⟨comprehensionGraph body, ?_⟩
  intro a y
  rw [comprehensionGraph_holds]
  constructor
  · intro h
    apply sem.extensionality
    funext z
    exact propext ((h z).trans (hspec a z))
  · intro hy
    subst y
    intro z
    exact (hspec a z).symm

theorem membership_of_elements {U : Type u} {ops : SetOps U} {A : U}
    {P : ClassOf U} (h : elements ops A = P) (z : U) : ops.mem z A ↔ P z :=
  Iff.of_eq (congrFun h z)

/-! ## Pair atoms instantiated from one graph formula -/

def pairAt (graph : Formula 3) {n : Nat} (out left right : Fin n) : Formula n :=
  rename (Fin.cases out (Fin.cases left (fun _ => right))) graph

theorem pairAt_holds {U : Type u} (mem : U → U → Prop) (pair : U → U → U)
    (graph : Formula 3)
    (hgraph : DefinesFunction mem (fun a : Assignment U 2 => pair (a 0) (a 1)) graph)
    {n : Nat} (out left right : Fin n) (v : Assignment U n) :
    (pairAt graph out left right).holds mem (fun _ => True) v ↔
      v out = pair (v left) (v right) := by
  unfold pairAt
  rw [rename_holds]
  have heq : (fun i => v (Fin.cases out (Fin.cases left (fun _ => right)) i)) =
      extend (v out) (extend (v left) (fun _ : Fin 1 => v right)) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [heq]
  exact hgraph (extend (v left) (fun _ : Fin 1 => v right)) (v out)

/-! ## Elementary set functions -/

theorem empty_definable {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops)
    (hempty : ∀ z, ¬ ops.mem z ops.empty) :
    FirstOrderDefinable ops.mem (fun _ : Assignment U 0 => ops.empty) := by
  apply definable_of_membership sem _ Formula.falsum
  intro a z
  exact ⟨False.elim, fun h => hempty z h⟩

theorem singleton_definable {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) :
    FirstOrderDefinable ops.mem (fun a : Assignment U 1 => ops.singleton (a 0)) := by
  apply definable_of_membership sem _ (Formula.equal 0 1)
  intro a z
  exact (membership_of_elements (sem.singleton_elements (a 0)) z).symm

theorem intersection_definable {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) :
    FirstOrderDefinable ops.mem
      (fun a : Assignment U 2 => ops.intersection (a 0) (a 1)) := by
  apply definable_of_membership sem _ (.conj (.member 0 1) (.member 0 2))
  intro a z
  exact (membership_of_elements (sem.intersection_elements (a 0) (a 1)) z).symm

theorem difference_definable {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) :
    FirstOrderDefinable ops.mem
      (fun a : Assignment U 2 => ops.difference (a 0) (a 1)) := by
  apply definable_of_membership sem _ (.conj (.member 0 1) (.neg (.member 0 2)))
  intro a z
  exact (membership_of_elements (sem.difference_elements (a 0) (a 1)) z).symm

def unionBody : Formula 2 :=
  .existsFirst (.conj (.member 0 2) (.member 1 0))

theorem unionSet_definable {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops)
    (hunion : ∀ A z, ops.mem z (ops.unionSet A) ↔ ∃ y, ops.mem y A ∧ ops.mem z y) :
    FirstOrderDefinable ops.mem (fun a : Assignment U 1 => ops.unionSet (a 0)) := by
  apply definable_of_membership sem _ unionBody
  intro a z
  simpa only [unionBody, Formula.holds, true_and] using! (hunion (a 0) z).symm

/-! ## Membership formulas using the pair graph -/

def productBody (p : Formula 3) : Formula 3 :=
  .existsFirst (.existsFirst
    (.conj (.member 1 3) (.conj (.member 0 4) (pairAt p 2 1 0))))

def domainBody (p : Formula 3) : Formula 2 :=
  .existsFirst (.existsFirst (.conj (pairAt p 0 2 1) (.member 0 3)))

def converseBody (p : Formula 3) : Formula 2 :=
  .existsFirst (.existsFirst (.existsFirst
    (.conj (pairAt p 0 2 1) (.conj (.member 0 4) (pairAt p 3 1 2)))))

def composeBody (p : Formula 3) : Formula 3 :=
  .existsFirst (.existsFirst (.existsFirst (.existsFirst (.existsFirst
    (.conj (pairAt p 1 4 3) (.conj (pairAt p 0 3 2)
      (.conj (.member 1 6) (.conj (.member 0 7) (pairAt p 5 4 2)))))))))

def membershipBody (p : Formula 3) : Formula 2 :=
  .existsFirst (.existsFirst
    (.conj (.member 1 3) (.conj (.member 0 3)
      (.conj (.member 1 0) (pairAt p 2 1 0)))))

def proj1Body (p : Formula 3) : Formula 2 :=
  .existsFirst (.existsFirst (.existsFirst
    (.conj (.member 2 4) (.conj (.member 1 4)
      (.conj (pairAt p 0 2 1) (pairAt p 3 0 2))))))

def proj2Body (p : Formula 3) : Formula 2 :=
  .existsFirst (.existsFirst (.existsFirst
    (.conj (.member 2 4) (.conj (.member 1 4)
      (.conj (pairAt p 0 2 1) (pairAt p 3 0 1))))))

section PairGraph

variable {U : Type u} {ops : SetOps U} (sem : FaithfulSetSemantics ops)
variable (p : Formula 3)
variable (hp : DefinesFunction ops.mem
  (fun a : Assignment U 2 => ops.pair (a 0) (a 1)) p)
include hp

theorem productBody_holds (a : Assignment U 2) (z : U) :
    (productBody p).holds ops.mem (fun _ => True) (extend z a) ↔
      ∃ x y, ops.mem x (a 0) ∧ ops.mem y (a 1) ∧ z = ops.pair x y := by
  simp only [productBody, Formula.holds, pairAt_holds ops.mem ops.pair p hp, true_and]
  rfl

theorem domainBody_holds (a : Assignment U 1) (z : U) :
    (domainBody p).holds ops.mem (fun _ => True) (extend z a) ↔
      ∃ y, ops.mem (ops.pair z y) (a 0) := by
  simp only [domainBody, Formula.holds, pairAt_holds ops.mem ops.pair p hp, true_and]
  constructor
  · rintro ⟨y, t, ht, hm⟩
    exact ⟨y, ht ▸ hm⟩
  · rintro ⟨y, hm⟩
    exact ⟨y, ops.pair z y, rfl, hm⟩

theorem converseBody_holds (a : Assignment U 1) (z : U) :
    (converseBody p).holds ops.mem (fun _ => True) (extend z a) ↔
      ∃ x y, ops.mem (ops.pair x y) (a 0) ∧ z = ops.pair y x := by
  simp only [converseBody, Formula.holds, pairAt_holds ops.mem ops.pair p hp, true_and]
  change (∃ x y t, t = ops.pair x y ∧ ops.mem t (a 0) ∧
    z = ops.pair y x) ↔ _
  constructor
  · rintro ⟨x, y, t, rfl, hm, hz⟩
    exact ⟨x, y, hm, hz⟩
  · rintro ⟨x, y, hm, hz⟩
    exact ⟨x, y, ops.pair x y, rfl, hm, hz⟩

theorem composeBody_holds (a : Assignment U 2) (z : U) :
    (composeBody p).holds ops.mem (fun _ => True) (extend z a) ↔
      ∃ x y w, ops.mem (ops.pair x y) (a 0) ∧
        ops.mem (ops.pair y w) (a 1) ∧ z = ops.pair x w := by
  simp only [composeBody, Formula.holds, pairAt_holds ops.mem ops.pair p hp, true_and]
  change (∃ x y w r s, r = ops.pair x y ∧ s = ops.pair y w ∧
    ops.mem r (a 0) ∧ ops.mem s (a 1) ∧ z = ops.pair x w) ↔ _
  constructor
  · rintro ⟨x, y, w, r, s, rfl, rfl, hr, hs, hz⟩
    exact ⟨x, y, w, hr, hs, hz⟩
  · rintro ⟨x, y, w, hr, hs, hz⟩
    exact ⟨x, y, w, ops.pair x y, ops.pair y w, rfl, rfl, hr, hs, hz⟩

theorem membershipBody_holds (a : Assignment U 1) (z : U) :
    (membershipBody p).holds ops.mem (fun _ => True) (extend z a) ↔
      ∃ x y, ops.mem x (a 0) ∧ ops.mem y (a 0) ∧
        ops.mem x y ∧ z = ops.pair x y := by
  simp only [membershipBody, Formula.holds,
    pairAt_holds ops.mem ops.pair p hp, true_and]
  rfl

theorem proj1Body_holds (a : Assignment U 1) (z : U) :
    (proj1Body p).holds ops.mem (fun _ => True) (extend z a) ↔
      ∃ x y, ops.mem x (a 0) ∧ ops.mem y (a 0) ∧
        z = ops.pair (ops.pair x y) x := by
  simp only [proj1Body, Formula.holds, pairAt_holds ops.mem ops.pair p hp, true_and]
  change (∃ x y t, ops.mem x (a 0) ∧ ops.mem y (a 0) ∧
    t = ops.pair x y ∧ z = ops.pair t x) ↔ _
  constructor
  · rintro ⟨x, y, t, hx, hy, rfl, hz⟩
    exact ⟨x, y, hx, hy, hz⟩
  · rintro ⟨x, y, hx, hy, hz⟩
    exact ⟨x, y, ops.pair x y, hx, hy, rfl, hz⟩

theorem proj2Body_holds (a : Assignment U 1) (z : U) :
    (proj2Body p).holds ops.mem (fun _ => True) (extend z a) ↔
      ∃ x y, ops.mem x (a 0) ∧ ops.mem y (a 0) ∧
        z = ops.pair (ops.pair x y) y := by
  simp only [proj2Body, Formula.holds, pairAt_holds ops.mem ops.pair p hp, true_and]
  change (∃ x y t, ops.mem x (a 0) ∧ ops.mem y (a 0) ∧
    t = ops.pair x y ∧ z = ops.pair t y) ↔ _
  constructor
  · rintro ⟨x, y, t, hx, hy, rfl, hz⟩
    exact ⟨x, y, hx, hy, hz⟩
  · rintro ⟨x, y, hx, hy, hz⟩
    exact ⟨x, y, ops.pair x y, hx, hy, rfl, hz⟩

include sem in
theorem product_definable : FirstOrderDefinable ops.mem
    (fun a : Assignment U 2 => ops.product (a 0) (a 1)) := by
  apply definable_of_membership sem _ (productBody p)
  intro a z
  rw [productBody_holds p hp]
  simpa only [BinaryLowering.sProduct, Relational.encodeRel, elements, and_assoc]
    using (membership_of_elements (sem.product_elements (a 0) (a 1)) z).symm

include sem in
theorem domain_definable : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.domain (a 0)) := by
  apply definable_of_membership sem _ (domainBody p)
  intro a z
  rw [domainBody_holds p hp]
  exact (membership_of_elements (sem.domain_elements (a 0)) z).symm

include sem in
theorem converse_definable : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.converse (a 0)) := by
  apply definable_of_membership sem _ (converseBody p)
  intro a z
  rw [converseBody_holds p hp,
    membership_of_elements (sem.converse_elements (a 0)) z]
  constructor
  · rintro ⟨x, y, hm, hz⟩
    exact ⟨y, x, hm, hz⟩
  · rintro ⟨x, y, hm, hz⟩
    exact ⟨y, x, hm, hz⟩

include sem in
theorem compose_definable : FirstOrderDefinable ops.mem
    (fun a : Assignment U 2 => ops.compose (a 0) (a 1)) := by
  apply definable_of_membership sem _ (composeBody p)
  intro a z
  rw [composeBody_holds p hp,
    membership_of_elements (sem.compose_elements (a 0) (a 1)) z]
  constructor
  · rintro ⟨x, y, w, hr, hs, hz⟩
    exact ⟨x, w, ⟨y, hr, hs⟩, hz⟩
  · rintro ⟨x, w, ⟨y, hr, hs⟩, hz⟩
    exact ⟨x, y, w, hr, hs, hz⟩

include sem in
theorem membershipRel_definable : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.membershipRel (a 0)) := by
  apply definable_of_membership sem _ (membershipBody p)
  intro a z
  rw [membershipBody_holds p hp]
  simpa only [Relational.encodeRel, BinaryLowering.ambientMembership, elements,
    and_assoc] using (membership_of_elements (sem.membershipRel_elements (a 0)) z).symm

include sem in
theorem proj1_definable : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.proj1 (a 0)) := by
  apply definable_of_membership sem _ (proj1Body p)
  intro a z
  rw [proj1Body_holds p hp, membership_of_elements (sem.proj1_elements (a 0)) z]
  constructor
  · rintro ⟨x, y, hx, hy, hz⟩
    exact ⟨ops.pair x y, x, ⟨y, hx, hy, rfl⟩, hz⟩
  · rintro ⟨t, x, ⟨y, hx, hy, ht⟩, hz⟩
    refine ⟨x, y, hx, hy, ?_⟩
    simpa only [ht] using hz

include sem in
theorem proj2_definable : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.proj2 (a 0)) := by
  apply definable_of_membership sem _ (proj2Body p)
  intro a z
  rw [proj2Body_holds p hp, membership_of_elements (sem.proj2_elements (a 0)) z]
  constructor
  · rintro ⟨x, y, hx, hy, hz⟩
    exact ⟨ops.pair x y, y, ⟨x, hx, hy, rfl⟩, hz⟩
  · rintro ⟨t, y, ⟨x, hx, hy, ht⟩, hz⟩
    refine ⟨x, y, hx, hy, ?_⟩
    simpa only [ht] using hz

end PairGraph

/-- All seed graphs are constructed from membership semantics and the one
pairing graph; no seed-definability conclusion is assumed. -/
theorem seedGraphs_of_semantics {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) (hempty : ∀ z, ¬ ops.mem z ops.empty)
    (hpair : FirstOrderDefinable ops.mem
      (fun a : Assignment U 2 => ops.pair (a 0) (a 1))) : SeedGraphs ops := by
  obtain ⟨p, hp⟩ := hpair
  exact {
    empty := empty_definable sem hempty
    singleton := singleton_definable sem
    membershipRel := membershipRel_definable sem p hp
    proj1 := proj1_definable sem p hp
    proj2 := proj2_definable sem p hp }

/-- All seven primitive graphs are constructed, leaving only ordinary
membership semantics and pair-code definability as inputs. -/
theorem operationGraphs_of_semantics {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops)
    (hunion : ∀ A z, ops.mem z (ops.unionSet A) ↔ ∃ y, ops.mem y A ∧ ops.mem z y)
    (hpair : FirstOrderDefinable ops.mem
      (fun a : Assignment U 2 => ops.pair (a 0) (a 1))) : OperationGraphs ops := by
  obtain ⟨p, hp⟩ := hpair
  exact {
    intersection := intersection_definable sem
    difference := difference_definable sem
    product := product_definable sem p hp
    domain := domain_definable sem p hp
    converse := converse_definable sem p hp
    compose := compose_definable sem p hp
    unionSet := unionSet_definable sem hunion }

end OperationalUniverses.SetOperationDefinability
