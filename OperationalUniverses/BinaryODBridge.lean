import OperationalUniverses.BinaryLowering
import OperationalUniverses.OrdinalDefinability
import OperationalUniverses.StageClosure

/-!
# From binary predicate constructions to actual singleton objects

`BinaryLowering` proves a construction of predicates using binary relational
operations.  This module transfers that proof to families of actual set
objects.  The transfer uses ordinary membership laws and extensionality; it
does not assume that every predicate is represented by a set.

The resulting theorem discharges `RealizesCompiledSingletons` from the six
binary operation closures and the explicit local generators.  Reflection,
ordinal definability of those generators, and a concrete model of the set
operation laws remain separate questions.

The tuple coding used by the imported lowering theorem is right-nested with
an end marker.  It uses the original projections over a pairing-closed local
domain.  No claim of closure under arbitrary unions or arbitrary singleton
formation is made here.
-/

namespace OperationalUniverses.BinaryODBridge

open FormulaCompiler
open Relational
open StageClosure

universe u v w

/-- The membership predicate of an actual set object. -/
def elements {U : Type u} (ops : SetOps U) (a : U) : ClassOf U :=
  fun z => ops.mem z a

/-- Concrete semantics of precisely the operations used by binary lowering.
Equalities of predicates abbreviate their pointwise membership equivalences.
In particular, the projection laws refer to the original domain `X × X`.
-/
structure FaithfulSetSemantics {U : Type u} (ops : SetOps U) : Prop where
  extensionality : ∀ {a b}, elements ops a = elements ops b → a = b
  pair_injective : PairInjective ops.pair
  singleton_elements : ∀ a,
    elements ops (ops.singleton a) = BinaryLowering.one a
  intersection_elements : ∀ a b,
    elements ops (ops.intersection a b) =
      BinaryLowering.sInter (elements ops a) (elements ops b)
  difference_elements : ∀ a b,
    elements ops (ops.difference a b) =
      BinaryLowering.sDiff (elements ops a) (elements ops b)
  product_elements : ∀ a b,
    elements ops (ops.product a b) =
      BinaryLowering.sProduct ops.pair (elements ops a) (elements ops b)
  domain_elements : ∀ a,
    elements ops (ops.domain a) = BinaryLowering.sDomain ops.pair (elements ops a)
  converse_elements : ∀ a,
    elements ops (ops.converse a) = BinaryLowering.sConverse ops.pair (elements ops a)
  compose_elements : ∀ a b,
    elements ops (ops.compose a b) =
      BinaryLowering.sCompose ops.pair (elements ops a) (elements ops b)
  proj1_elements : ∀ X,
    elements ops (ops.proj1 X) = encodeRel ops.pair (fstProj ops.pair (elements ops X))
  proj2_elements : ∀ X,
    elements ops (ops.proj2 X) = encodeRel ops.pair (sndProj ops.pair (elements ops X))
  membershipRel_elements : ∀ X,
    elements ops (ops.membershipRel X) =
      encodeRel ops.pair (BinaryLowering.ambientMembership ops.mem (elements ops X))

/-- Closure of an object family under the six operations actually needed for
formula lowering.  No singleton constructor is included in this interface. -/
structure BinaryObjectClosed {U : Type u} (ops : SetOps U) (C : ClassOf U) : Prop where
  intersection_mem : ∀ {a b}, C a → C b → C (ops.intersection a b)
  difference_mem : ∀ {a b}, C a → C b → C (ops.difference a b)
  product_mem : ∀ {a b}, C a → C b → C (ops.product a b)
  domain_mem : ∀ {a}, C a → C (ops.domain a)
  converse_mem : ∀ {a}, C a → C (ops.converse a)
  compose_mem : ∀ {a b}, C a → C b → C (ops.compose a b)

/-- A predicate represented by an object in `C`.  This definition does not
postulate a set object for each ambient predicate. -/
def Represented {U : Type u} (ops : SetOps U) (C : ClassOf U)
    (A : ClassOf U) : Prop :=
  ∃ a, C a ∧ elements ops a = A

/-- Actual operation membership laws transfer object closure to predicate
closure.  Each operation constructs the representing object explicitly. -/
theorem represented_closed {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) {C : ClassOf U}
    (hC : BinaryObjectClosed ops C) :
    BinaryLowering.Closed ops.pair (Represented ops C) where
  inter_mem := by
    rintro A B ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨ops.intersection a b, hC.intersection_mem ha hb,
      sem.intersection_elements a b⟩
  diff_mem := by
    rintro A B ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨ops.difference a b, hC.difference_mem ha hb,
      sem.difference_elements a b⟩
  product_mem := by
    rintro A B ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨ops.product a b, hC.product_mem ha hb, sem.product_elements a b⟩
  domain_mem := by
    rintro A ⟨a, ha, rfl⟩
    exact ⟨ops.domain a, hC.domain_mem ha, sem.domain_elements a⟩
  converse_mem := by
    rintro A ⟨a, ha, rfl⟩
    exact ⟨ops.converse a, hC.converse_mem ha, sem.converse_elements a⟩
  compose_mem := by
    rintro A B ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨ops.compose a b, hC.compose_mem ha hb, sem.compose_elements a b⟩

/-- Faithfulness identifies a represented singleton predicate with the
literal singleton object supplied by the set operations. -/
theorem represented_singleton_iff {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) {C : ClassOf U} (a : U) :
    Represented ops C (BinaryLowering.one a) ↔ C (ops.singleton a) := by
  constructor
  · rintro ⟨b, hb, he⟩
    have hba : b = ops.singleton a :=
      sem.extensionality (he.trans (sem.singleton_elements a).symm)
    exact hba ▸ hb
  · intro ha
    exact ⟨ops.singleton a, ha, sem.singleton_elements a⟩

/-- The imported binary construction generates an actual singleton object.
Only the listed parameter singletons are used. -/
theorem unique_formula_singleton {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) {C : ClassOf U}
    (hC : BinaryObjectClosed ops C) (X d : U)
    (hX : C X) (hdset : C (ops.singleton d)) (hd : ops.mem d X)
    (hpair : ∀ {a b}, ops.mem a X → ops.mem b X → ops.mem (ops.pair a b) X)
    (hp : C (ops.proj1 X)) (hq : C (ops.proj2 X))
    (hE : C (ops.membershipRel X))
    {n : Nat} (p : Formula (n + 1)) (params : Assignment U n)
    (hparams : TupleIn (elements ops X) params)
    (hseeds : ∀ i, C (ops.singleton (params i)))
    (a : U) (ha : ops.mem a X)
    (hdef : p.holds ops.mem (elements ops X) (extend a params))
    (hunique : ∀ x, ops.mem x X →
      p.holds ops.mem (elements ops X) (extend x params) → x = a) :
    C (ops.singleton a) := by
  apply (represented_singleton_iff sem a).mp
  exact BinaryLowering.binary_unique_singleton_mem sem.pair_injective ops.mem
    (represented_closed sem hC) ⟨X, hX, rfl⟩
    ((represented_singleton_iff sem d).mpr hdset) hd hpair
    ⟨ops.proj1 X, hp, sem.proj1_elements X⟩
    ⟨ops.proj2 X, hq, sem.proj2_elements X⟩
    ⟨ops.membershipRel X, hE, sem.membershipRel_elements X⟩
    p params hparams
    (fun i => (represented_singleton_iff sem (params i)).mpr (hseeds i))
    a ha hdef hunique

/-- The same result in exactly the singleton-section form used by the
ordinal-definability comparison. -/
theorem compiled_section_singleton {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) {C : ClassOf U}
    (hC : BinaryObjectClosed ops C) (X d : U)
    (hX : C X) (hdset : C (ops.singleton d)) (hd : ops.mem d X)
    (hpair : ∀ {a b}, ops.mem a X → ops.mem b X → ops.mem (ops.pair a b) X)
    (hp : C (ops.proj1 X)) (hq : C (ops.proj2 X))
    (hE : C (ops.membershipRel X))
    {n : Nat} (p : Formula (n + 1)) (params : Assignment U n)
    (hparams : TupleIn (elements ops X) params)
    (hseeds : ∀ i, C (ops.singleton (params i))) (a : U)
    (hsection : parameterSection ops.mem (elements ops X) (compile p) params =
      (fun y => y = a)) : C (ops.singleton a) := by
  have hdef : parameterSection ops.mem (elements ops X) (compile p) params a := by
    rw [hsection]
  have ha := (compiled_section_iff ops.mem (elements ops X) p params hparams a).mp hdef
  apply unique_formula_singleton sem hC X d hX hdset hd hpair hp hq hE
    p params hparams hseeds a ha.1 ha.2
  intro y hy hpy
  have h := (compiled_section_iff ops.mem (elements ops X) p params hparams y).mpr
    ⟨hy, hpy⟩
  rw [hsection] at h
  exact h

/-! ## The original stage closure -/

theorem relGenerated_binaryClosed {U : Type u} (ops : SetOps U) (X : U) :
    BinaryObjectClosed ops (RelGenerated ops X) where
  intersection_mem := RelGenerated.intersection
  difference_mem := RelGenerated.difference
  product_mem := RelGenerated.product
  domain_mem := RelGenerated.domain
  converse_mem := RelGenerated.converse
  compose_mem := RelGenerated.compose

/-- In the original closure, all required objects and parameter singletons
are supplied by its defining constructors.  Pair closure is a condition on
the local domain, not a derived property of an arbitrary initial set. -/
theorem relGenerated_compiled_singleton {U : Type u} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) (X d : U) (hd : ops.mem d X)
    (hpair : ∀ {a b}, ops.mem a X → ops.mem b X → ops.mem (ops.pair a b) X)
    {n : Nat} (p : Formula (n + 1)) (params : Assignment U n)
    (hparams : TupleIn (elements ops X) params) (a : U)
    (hsection : parameterSection ops.mem (elements ops X) (compile p) params =
      (fun y => y = a)) : RelGenerated ops X (ops.singleton a) := by
  exact compiled_section_singleton sem (relGenerated_binaryClosed ops X)
    X d (base_set ops X) (RelGenerated.singleton hd) hd hpair
    RelGenerated.proj1 RelGenerated.proj2 RelGenerated.membershipRel
    p params hparams (fun i => RelGenerated.singleton (hparams i)) a hsection

/-! ## Discharging the former realization input -/

/-- Derive `RealizesCompiledSingletons` for any concrete finitary signature.
The hypotheses are primitive operation closure, the ordinary set semantics,
and explicit local generators.  Algebraic lowering is proved, not assumed.

For an OD construction, `parameterSingletons` requires only ordinal
parameters belonging to the local domain.  It does not grant singleton seeds
for all members of the ambient rank set.
-/
theorem realizesCompiledSingletons_of_binaryOperations
    {U : Type u} {I : Type v} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) (isOrdinal : ClassOf U)
    (domains : I → ClassOf U) (bases : I → U) (marker : I → U)
    (sig : Signature.{u,w} U) (seed : I → ClassOf U)
    (domain_eq : ∀ i, domains i = elements ops (bases i))
    (operationClosed : ∀ i, BinaryObjectClosed ops (Generated sig (seed i)))
    (baseGenerated : ∀ i, Generated sig (seed i) (bases i))
    (markerGenerated : ∀ i, Generated sig (seed i) (ops.singleton (marker i)))
    (markerIn : ∀ i, ops.mem (marker i) (bases i))
    (pairClosed : ∀ i {a b}, ops.mem a (bases i) → ops.mem b (bases i) →
      ops.mem (ops.pair a b) (bases i))
    (proj1Generated : ∀ i, Generated sig (seed i) (ops.proj1 (bases i)))
    (proj2Generated : ∀ i, Generated sig (seed i) (ops.proj2 (bases i)))
    (membershipGenerated : ∀ i, Generated sig (seed i) (ops.membershipRel (bases i)))
    (parameterSingletons : ∀ i x, isOrdinal x → domains i x →
      Generated sig (seed i) (ops.singleton x)) :
    OrdinalDefinability.RealizesCompiledSingletons ops.mem isOrdinal domains
      sig seed ops.singleton := by
  intro i n params p x ho hparams hsection
  have hseeds := fun j => parameterSingletons i (params j) (ho j) (hparams j)
  rw [domain_eq i] at hparams hsection
  exact compiled_section_singleton sem (operationClosed i) (bases i) (marker i)
    (baseGenerated i) (markerGenerated i) (markerIn i) (pairClosed i)
    (proj1Generated i) (proj2Generated i) (membershipGenerated i)
    p params hparams hseeds x hsection

end OperationalUniverses.BinaryODBridge
