import OperationalUniverses.ActualNaming
import OperationalUniverses.DefinableClosure

/-!
# Ordinal naming from genuine first-order graph formulas

The hypotheses in this module concern finite formulas for actual function
graphs.  They are independent of OD and of operational generation.  The
syntactic preservation theorem in `DefinableClosure` converts these graph
formulas into new ordinal definitions, so seed and operation soundness are
proved here rather than assumed.

Local domain objects are obtained by applying a parameter-free definable
unary function to designated ordinal indices.  In the intended application
this function supplies the rank sets.  No concrete rank function, rank-set
formula, or reflection theorem is constructed in this module.
-/

namespace OperationalUniverses.DefinableNaming

open StageClosure
open FormulaCompiler
open OrdinalDefinability
open BinaryODBridge
open DefinableClosure

universe u v w

/-- Parameter-free graph formulas for the fixed seed operations.
Each field supplies a genuine `Formula` witness with only output/input
variables; it makes no reference to ordinal definability. -/
structure SeedGraphs {U : Type u} (ops : SetOps U) : Prop where
  empty : FirstOrderDefinable ops.mem (fun _ : Assignment U 0 => ops.empty)
  singleton : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.singleton (a 0))
  membershipRel : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.membershipRel (a 0))
  proj1 : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.proj1 (a 0))
  proj2 : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.proj2 (a 0))

/-- Parameter-free graph formulas for the seven actual primitive functions.
The arity of every graph is explicit. -/
structure OperationGraphs {U : Type u} (ops : SetOps U) : Prop where
  intersection : FirstOrderDefinable ops.mem
    (fun a : Assignment U 2 => ops.intersection (a 0) (a 1))
  difference : FirstOrderDefinable ops.mem
    (fun a : Assignment U 2 => ops.difference (a 0) (a 1))
  product : FirstOrderDefinable ops.mem
    (fun a : Assignment U 2 => ops.product (a 0) (a 1))
  domain : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.domain (a 0))
  converse : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.converse (a 0))
  compose : FirstOrderDefinable ops.mem
    (fun a : Assignment U 2 => ops.compose (a 0) (a 1))
  unionSet : FirstOrderDefinable ops.mem
    (fun a : Assignment U 1 => ops.unionSet (a 0))

/-- Every concrete operation symbol has the required graph formula. -/
theorem signature_graphs {U : Type u} {ops : SetOps U}
    (graphs : OperationGraphs ops) :
    ∀ s : (RelationalSignature.signature ops).Symbol,
      FirstOrderDefinable ops.mem ((RelationalSignature.signature ops).eval s) := by
  intro s
  cases s with
  | intersection => exact graphs.intersection
  | difference => exact graphs.difference
  | product => exact graphs.product
  | domain => exact graphs.domain
  | converse => exact graphs.converse
  | compose => exact graphs.compose
  | unionSet => exact graphs.unionSet

/-- Operation soundness follows from actual graph formulas and the proved
syntactic construction of definitions for function outputs. -/
theorem operation_sound {U : Type u} {ops : SetOps U}
    (isOrdinal : ClassOf U) (graphs : OperationGraphs ops) :
    OperationalUniverses.Closed (RelationalSignature.signature ops)
      (SemanticOD ops.mem isOrdinal) :=
  signature_operationSound ops.mem isOrdinal (RelationalSignature.signature ops)
    (signature_graphs graphs)

/-- The domain objects are OD because their indices are ordinal parameters
and the domain-generating function has a parameter-free graph formula. -/
theorem domain_objects_semanticOD {U : Type u} {I : Type v}
    (mem : U → U → Prop) (isOrdinal : ClassOf U)
    (domainGenerator : U → U) (indices : I → U)
    (indexOrdinal : ∀ i, isOrdinal (indices i))
    (domainGraph : FirstOrderDefinable mem
      (fun a : Assignment U 1 => domainGenerator (a 0))) :
    ∀ i, SemanticOD mem isOrdinal (domainGenerator (indices i)) := by
  intro i
  exact semanticOD_unary mem isOrdinal domainGenerator domainGraph
    (ordinal_semanticOD mem isOrdinal (indexOrdinal i))

/-- Every constructor of the actual local seed family is sound.  In the
ordinal-singleton case the parameter names itself by equality; arbitrary
elements of the local domain are never granted as parameters. -/
theorem seed_semantic_sound {U : Type u} {I : Type v} {ops : SetOps U}
    (isOrdinal : ClassOf U) (bases : I → U) (graphs : SeedGraphs ops)
    (baseSound : ∀ i, SemanticOD ops.mem isOrdinal (bases i)) :
    ∀ i x, RelationalSignature.Seed ops isOrdinal (bases i) x →
      SemanticOD ops.mem isOrdinal x := by
  intro i x hx
  cases hx with
  | domain => exact baseSound i
  | empty => exact constant_semanticOD ops.mem isOrdinal ops.empty graphs.empty
  | membership =>
    exact semanticOD_unary ops.mem isOrdinal ops.membershipRel graphs.membershipRel
      (baseSound i)
  | proj1 =>
    exact semanticOD_unary ops.mem isOrdinal ops.proj1 graphs.proj1 (baseSound i)
  | proj2 =>
    exact semanticOD_unary ops.mem isOrdinal ops.proj2 graphs.proj2 (baseSound i)
  | ordinalSingleton ho _ =>
    exact semanticOD_unary ops.mem isOrdinal ops.singleton graphs.singleton
      (ordinal_semanticOD ops.mem isOrdinal ho)

section Comparison

variable {U : Type u} {I : Type v} {ops : SetOps U}
variable (sem : FaithfulSetSemantics ops) (isOrdinal : ClassOf U)
variable (domainGenerator : U → U) (indices marker : I → U)
variable (indexOrdinal : ∀ i, isOrdinal (indices i))
variable (domainGraph : FirstOrderDefinable ops.mem
  (fun a : Assignment U 1 => domainGenerator (a 0)))
variable (seedGraphs : SeedGraphs ops) (operationGraphs : OperationGraphs ops)
variable (markerOrdinal : ∀ i, isOrdinal (marker i))
variable (markerIn : ∀ i, ops.mem (marker i) (domainGenerator (indices i)))
variable (pairClosed : ∀ i {a b},
  ops.mem a (domainGenerator (indices i)) → ops.mem b (domainGenerator (indices i)) →
    ops.mem (ops.pair a b) (domainGenerator (indices i)))
variable (reflect : ReflectsOrdinalDefinitions ops.mem isOrdinal
  (fun i => elements ops (domainGenerator (indices i))))

include sem indexOrdinal domainGraph seedGraphs operationGraphs
include markerOrdinal markerIn pairClosed reflect

/-- The concrete algebra equals independently defined semantic OD.  Seed
soundness and primitive-operation soundness are consequences of finite graph
formulas, and formula-to-binary lowering is a proved construction. -/
theorem definableNamingOD_eq_semanticOD :
    OperationalOD (RelationalSignature.signature ops)
      (fun i => RelationalSignature.Seed ops isOrdinal (domainGenerator (indices i))) =
      SemanticOD ops.mem isOrdinal := by
  exact ActualNaming.namingOD_eq_semanticOD sem isOrdinal
    (fun i => domainGenerator (indices i)) marker markerOrdinal markerIn pairClosed reflect
    (seed_semantic_sound isOrdinal _ seedGraphs
      (domain_objects_semanticOD ops.mem isOrdinal domainGenerator indices
        indexOrdinal domainGraph))
    (operation_sound isOrdinal operationGraphs)

/-- The hereditary part of the concrete, ordinal-indexed naming algebra is
semantic HOD under the remaining explicit set semantics and reflection inputs. -/
theorem definableNamingHOD_eq_semanticHOD :
    OperationalHOD ops.mem (RelationalSignature.signature ops)
      (fun i => RelationalSignature.Seed ops isOrdinal (domainGenerator (indices i))) =
      SemanticHOD ops.mem isOrdinal := by
  exact ActualNaming.namingHOD_eq_semanticHOD sem isOrdinal
    (fun i => domainGenerator (indices i)) marker markerOrdinal markerIn pairClosed reflect
    (seed_semantic_sound isOrdinal _ seedGraphs
      (domain_objects_semanticOD ops.mem isOrdinal domainGenerator indices
        indexOrdinal domainGraph))
    (operation_sound isOrdinal operationGraphs)

/-- The actual recursive named-rank hierarchy exhausts semantic HOD once
the supplied well-founded rank hierarchy covers every object. -/
theorem definableNamingStages_exhaust_semanticHOD {J : Type w}
    (lt : J → J → Prop) (wf : WellFounded lt)
    (rankCoverage : ∀ x, ∃ a, RankHierarchy.rankStages ops.mem lt wf a x) :
    Hereditary.StageUnion
      (RankHierarchy.namedStages ops.mem lt wf
        (OperationalOD (RelationalSignature.signature ops)
          (fun i => RelationalSignature.Seed ops isOrdinal (domainGenerator (indices i))))) =
      SemanticHOD ops.mem isOrdinal := by
  exact ActualNaming.namingStages_exhaust_semanticHOD sem isOrdinal
    (fun i => domainGenerator (indices i)) marker markerOrdinal markerIn pairClosed reflect
    (seed_semantic_sound isOrdinal _ seedGraphs
      (domain_objects_semanticOD ops.mem isOrdinal domainGenerator indices
        indexOrdinal domainGraph))
    (operation_sound isOrdinal operationGraphs) lt wf rankCoverage

end Comparison

end OperationalUniverses.DefinableNaming
