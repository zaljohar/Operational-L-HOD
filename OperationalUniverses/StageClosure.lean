import Std

/-!
# The exact finite generation rule and its successor-stage consequences

`RelGenerated ops X` formalizes the original relational-power closure.
Singletons are seeded only for members of the initial set `X`.  In
particular, there is no constructor that automatically forms the singleton
of an arbitrary newly generated object.  Union is unary, and there is no
constructor for unions of arbitrary subfamilies.

`SetOps` is an explicit interface of operations and equations.  It does
not assert that an arbitrary type is a model of set theory.  Every law used
below is a field of the interface; all hierarchy assumptions are explicit.
-/

namespace OperationalUniverses.StageClosure

universe u v

/-- The operation symbols in the question, together with the three
equations used in the elementary generation arguments. -/
structure SetOps (U : Type u) where
  mem : U → U → Prop
  empty : U
  singleton : U → U
  unionSet : U → U
  binaryUnion : U → U → U
  intersection : U → U → U
  difference : U → U → U
  product : U → U → U
  domain : U → U
  converse : U → U
  compose : U → U → U
  diag : U → U
  membershipRel : U → U
  intersectionRel : U → U
  proj1 : U → U
  proj2 : U → U
  singletonLift : U → U
  pairRelation : U → Prop
  pair : U → U → U
  union_singleton : ∀ x, unionSet (singleton x) = x
  domain_diag : ∀ X, domain (diag X) = X
  prod_singletons : ∀ a b, product (singleton a) (singleton b) = singleton (pair a b)

def SetOps.Subset {U : Type u} (ops : SetOps U) (A B : U) : Prop :=
  ∀ x, ops.mem x A → ops.mem x B

/-- Exactly the original generators and finite closure operations. -/
inductive RelGenerated {U : Type u} (ops : SetOps U) (X : U) : U → Prop
  | empty : RelGenerated ops X ops.empty
  | singleton {x} : ops.mem x X → RelGenerated ops X (ops.singleton x)
  | diag : RelGenerated ops X (ops.diag X)
  | membershipRel : RelGenerated ops X (ops.membershipRel X)
  | intersectionRel : RelGenerated ops X (ops.intersectionRel X)
  | proj1 : RelGenerated ops X (ops.proj1 X)
  | proj2 : RelGenerated ops X (ops.proj2 X)
  | binaryUnion {a b} : RelGenerated ops X a → RelGenerated ops X b →
      RelGenerated ops X (ops.binaryUnion a b)
  | intersection {a b} : RelGenerated ops X a → RelGenerated ops X b →
      RelGenerated ops X (ops.intersection a b)
  | difference {a b} : RelGenerated ops X a → RelGenerated ops X b →
      RelGenerated ops X (ops.difference a b)
  | unionSet {a} : RelGenerated ops X a → RelGenerated ops X (ops.unionSet a)
  | product {a b} : RelGenerated ops X a → RelGenerated ops X b →
      RelGenerated ops X (ops.product a b)
  | domain {a} : RelGenerated ops X a → RelGenerated ops X (ops.domain a)
  | converse {a} : RelGenerated ops X a → RelGenerated ops X (ops.converse a)
  | compose {a b} : RelGenerated ops X a → RelGenerated ops X b →
      RelGenerated ops X (ops.compose a b)
  | singletonLift {a} : RelGenerated ops X a → ops.pairRelation a →
      ops.Subset (ops.singletonLift a) X →
      RelGenerated ops X (ops.singletonLift a)

/-- A target family satisfying precisely these same generation rules. -/
structure GeneratedClosed {U : Type u} (ops : SetOps U) (X : U)
    (C : U → Prop) : Prop where
  empty_mem : C ops.empty
  singleton_mem : ∀ {x}, ops.mem x X → C (ops.singleton x)
  diag_mem : C (ops.diag X)
  membershipRel_mem : C (ops.membershipRel X)
  intersectionRel_mem : C (ops.intersectionRel X)
  proj1_mem : C (ops.proj1 X)
  proj2_mem : C (ops.proj2 X)
  binaryUnion_mem : ∀ {a b}, C a → C b → C (ops.binaryUnion a b)
  intersection_mem : ∀ {a b}, C a → C b → C (ops.intersection a b)
  difference_mem : ∀ {a b}, C a → C b → C (ops.difference a b)
  unionSet_mem : ∀ {a}, C a → C (ops.unionSet a)
  product_mem : ∀ {a b}, C a → C b → C (ops.product a b)
  domain_mem : ∀ {a}, C a → C (ops.domain a)
  converse_mem : ∀ {a}, C a → C (ops.converse a)
  compose_mem : ∀ {a b}, C a → C b → C (ops.compose a b)
  singletonLift_mem : ∀ {a}, C a → ops.pairRelation a →
    ops.Subset (ops.singletonLift a) X → C (ops.singletonLift a)

/-- The inductively generated family satisfies all the required rules. -/
theorem relGenerated_closed {U : Type u} (ops : SetOps U) (X : U) :
    GeneratedClosed ops X (RelGenerated ops X) where
  empty_mem := RelGenerated.empty
  singleton_mem := RelGenerated.singleton
  diag_mem := RelGenerated.diag
  membershipRel_mem := RelGenerated.membershipRel
  intersectionRel_mem := RelGenerated.intersectionRel
  proj1_mem := RelGenerated.proj1
  proj2_mem := RelGenerated.proj2
  binaryUnion_mem := RelGenerated.binaryUnion
  intersection_mem := RelGenerated.intersection
  difference_mem := RelGenerated.difference
  unionSet_mem := RelGenerated.unionSet
  product_mem := RelGenerated.product
  domain_mem := RelGenerated.domain
  converse_mem := RelGenerated.converse
  compose_mem := RelGenerated.compose
  singletonLift_mem := RelGenerated.singletonLift

/-- Universal leastness, proved by induction on finite derivations. -/
theorem relGenerated_le {U : Type u} {ops : SetOps U} {X : U}
    {C : U → Prop} (hC : GeneratedClosed ops X C) {y : U}
    (hy : RelGenerated ops X y) : C y := by
  induction hy with
  | empty => exact hC.empty_mem
  | singleton hx => exact hC.singleton_mem hx
  | diag => exact hC.diag_mem
  | membershipRel => exact hC.membershipRel_mem
  | intersectionRel => exact hC.intersectionRel_mem
  | proj1 => exact hC.proj1_mem
  | proj2 => exact hC.proj2_mem
  | binaryUnion _ _ ha hb => exact hC.binaryUnion_mem ha hb
  | intersection _ _ ha hb => exact hC.intersection_mem ha hb
  | difference _ _ ha hb => exact hC.difference_mem ha hb
  | unionSet _ ha => exact hC.unionSet_mem ha
  | product _ _ ha hb => exact hC.product_mem ha hb
  | domain _ ha => exact hC.domain_mem ha
  | converse _ ha => exact hC.converse_mem ha
  | compose _ _ ha hb => exact hC.compose_mem ha hb
  | singletonLift _ hpair hsub ha => exact hC.singletonLift_mem ha hpair hsub

theorem relGenerated_iff_all_closed {U : Type u} {ops : SetOps U} {X y : U} :
    RelGenerated ops X y ↔
      ∀ C : U → Prop, GeneratedClosed ops X C → C y := by
  constructor
  · intro hy C hC
    exact relGenerated_le hC hy
  · intro h
    exact h (RelGenerated ops X) (relGenerated_closed ops X)

/-! ## Elementary generation facts -/

/-- Every element of the initial set is generated, using unary union. -/
theorem seed_element {U : Type u} {ops : SetOps U} {X x : U}
    (hx : ops.mem x X) : RelGenerated ops X x := by
  have h := RelGenerated.unionSet (RelGenerated.singleton (ops := ops) hx)
  simpa only [ops.union_singleton] using h

/-- The initial set itself is generated, as the domain of its diagonal. -/
theorem base_set {U : Type u} (ops : SetOps U) (X : U) :
    RelGenerated ops X X := by
  have h : RelGenerated ops X (ops.domain (ops.diag X)) :=
    RelGenerated.domain RelGenerated.diag
  simpa only [ops.domain_diag] using h

theorem singleton_point_pair {U : Type u} {ops : SetOps U} {X a b : U}
    (ha : ops.mem a X) (hb : ops.mem b X) :
    RelGenerated ops X (ops.singleton (ops.pair a b)) := by
  have h := RelGenerated.product
    (RelGenerated.singleton (ops := ops) ha) (RelGenerated.singleton hb)
  simpa only [ops.prod_singletons] using h

/-- A point pair of two initial elements is itself generated. -/
theorem point_pair {U : Type u} {ops : SetOps U} {X a b : U}
    (ha : ops.mem a X) (hb : ops.mem b X) :
    RelGenerated ops X (ops.pair a b) := by
  have h := RelGenerated.unionSet (singleton_point_pair ha hb)
  simpa only [ops.union_singleton] using h

/-! ## Successor hierarchy: all stage assumptions are explicit -/

structure SuccessorHierarchy {U : Type u} (ops : SetOps U) (I : Type v) where
  stage : I → U
  succ : I → I
  stage_succ : ∀ i x,
    ops.mem x (stage (succ i)) ↔ RelGenerated ops (stage i) x

theorem step_cumulative {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (i : I) :
    ops.Subset (H.stage i) (H.stage (H.succ i)) := by
  intro x hx
  exact (H.stage_succ i x).mpr (seed_element hx)

theorem step_contains_stage {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (i : I) :
    ops.mem (H.stage i) (H.stage (H.succ i)) := by
  exact (H.stage_succ i (H.stage i)).mpr (base_set ops (H.stage i))

theorem step_contains_pair {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (i : I) {a b : U}
    (ha : ops.mem a (H.stage i)) (hb : ops.mem b (H.stage i)) :
    ops.mem (ops.pair a b) (H.stage (H.succ i)) := by
  exact (H.stage_succ i (ops.pair a b)).mpr (point_pair ha hb)

def Global {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (x : U) : Prop :=
  ∃ i, ops.mem x (H.stage i)

def Directed {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) : Prop :=
  ∀ i j, ∃ k, ops.Subset (H.stage i) (H.stage k) ∧
    ops.Subset (H.stage j) (H.stage k)

theorem stage_global {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (i : I) : Global H (H.stage i) := by
  exact ⟨H.succ i, step_contains_stage H i⟩

theorem global_empty {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hI : Nonempty I) : Global H ops.empty := by
  obtain ⟨i⟩ := hI
  exact ⟨H.succ i, (H.stage_succ i ops.empty).mpr RelGenerated.empty⟩

theorem global_singleton {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) {x : U} (hx : Global H x) :
    Global H (ops.singleton x) := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨H.succ i,
    (H.stage_succ i (ops.singleton x)).mpr (RelGenerated.singleton hi)⟩

/-- Any unary rule in the finite generation relation lifts to the class
union.  This theorem asserts no collection or transitivity property. -/
theorem global_unary {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (f : U → U)
    (hf : ∀ X a, RelGenerated ops X a → RelGenerated ops X (f a))
    {a : U} (ha : Global H a) : Global H (f a) := by
  obtain ⟨i, hi⟩ := ha
  exact ⟨H.succ i, (H.stage_succ i (f a)).mpr (hf (H.stage i) a (seed_element hi))⟩

/-- Binary rules lift once the two inputs have a common stage. -/
theorem global_binary {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hdir : Directed H) (f : U → U → U)
    (hf : ∀ X a b, RelGenerated ops X a → RelGenerated ops X b →
      RelGenerated ops X (f a b))
    {a b : U} (ha : Global H a) (hb : Global H b) : Global H (f a b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hik, hjk⟩ := hdir i j
  exact ⟨H.succ k, (H.stage_succ k (f a b)).mpr
    (hf (H.stage k) a b (seed_element (hik a hi)) (seed_element (hjk b hj)))⟩

theorem global_unionSet {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) {a : U} (ha : Global H a) :
    Global H (ops.unionSet a) :=
  global_unary H ops.unionSet (fun _ _ => RelGenerated.unionSet) ha

theorem global_domain {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) {a : U} (ha : Global H a) :
    Global H (ops.domain a) :=
  global_unary H ops.domain (fun _ _ => RelGenerated.domain) ha

theorem global_converse {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) {a : U} (ha : Global H a) :
    Global H (ops.converse a) :=
  global_unary H ops.converse (fun _ _ => RelGenerated.converse) ha

theorem global_binaryUnion {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hdir : Directed H)
    {a b : U} (ha : Global H a) (hb : Global H b) :
    Global H (ops.binaryUnion a b) :=
  global_binary H hdir ops.binaryUnion (fun _ _ _ => RelGenerated.binaryUnion) ha hb

theorem global_intersection {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hdir : Directed H)
    {a b : U} (ha : Global H a) (hb : Global H b) :
    Global H (ops.intersection a b) :=
  global_binary H hdir ops.intersection (fun _ _ _ => RelGenerated.intersection) ha hb

theorem global_difference {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hdir : Directed H)
    {a b : U} (ha : Global H a) (hb : Global H b) :
    Global H (ops.difference a b) :=
  global_binary H hdir ops.difference (fun _ _ _ => RelGenerated.difference) ha hb

theorem global_product {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hdir : Directed H)
    {a b : U} (ha : Global H a) (hb : Global H b) :
    Global H (ops.product a b) :=
  global_binary H hdir ops.product (fun _ _ _ => RelGenerated.product) ha hb

theorem global_compose {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hdir : Directed H)
    {a b : U} (ha : Global H a) (hb : Global H b) :
    Global H (ops.compose a b) :=
  global_binary H hdir ops.compose (fun _ _ _ => RelGenerated.compose) ha hb

theorem global_point_pair {U : Type u} {I : Type v} {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hdir : Directed H)
    {a b : U} (ha : Global H a) (hb : Global H b) :
    Global H (ops.pair a b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hik, hjk⟩ := hdir i j
  exact ⟨H.succ k, step_contains_pair H k (hik a hi) (hjk b hj)⟩

end OperationalUniverses.StageClosure
