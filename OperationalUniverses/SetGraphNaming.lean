import OperationalUniverses.DefinableNaming
import OperationalUniverses.SetOperationDefinability

/-!
# Naming comparisons with the primitive graph formulas constructed

The graph formulas for all seven operations and all seed functions are
constructed in `SetOperationDefinability`.  They are discharged here.

The remaining first-order definability inputs are a graph for the designated
ordered-pair coding and a graph for the ordinal-to-domain generator.  The
remaining set-theoretic inputs are faithful set semantics, suitable ordinal
indices and markers, pairing closure of the local domains, and ambient
reflection.  This module still does not instantiate a concrete ZF universe,
actual V_theta sets, or the reflection theorem for them.
-/

namespace OperationalUniverses.SetGraphNaming

open StageClosure FormulaCompiler OrdinalDefinability BinaryODBridge
open DefinableClosure

universe u v w

variable {U : Type u} {I : Type v} {ops : SetOps U}
variable (sem : FaithfulSetSemantics ops)
variable (emptyLaw : ∀ z, ¬ ops.mem z ops.empty)
variable (unionLaw : ∀ A z, ops.mem z (ops.unionSet A) ↔
  ∃ y, ops.mem y A ∧ ops.mem z y)
variable (pairGraph : FirstOrderDefinable ops.mem
  (fun a : Assignment U 2 => ops.pair (a 0) (a 1)))
variable (isOrdinal : ClassOf U) (domainGenerator : U → U) (indices marker : I → U)
variable (indexOrdinal : ∀ i, isOrdinal (indices i))
variable (domainGraph : FirstOrderDefinable ops.mem
  (fun a : Assignment U 1 => domainGenerator (a 0)))
variable (markerOrdinal : ∀ i, isOrdinal (marker i))
variable (markerIn : ∀ i, ops.mem (marker i) (domainGenerator (indices i)))
variable (pairClosed : ∀ i {a b},
  ops.mem a (domainGenerator (indices i)) → ops.mem b (domainGenerator (indices i)) →
    ops.mem (ops.pair a b) (domainGenerator (indices i)))
variable (reflect : ReflectsOrdinalDefinitions ops.mem isOrdinal
  (fun i => elements ops (domainGenerator (indices i))))

include sem emptyLaw unionLaw pairGraph indexOrdinal domainGraph
include markerOrdinal markerIn pairClosed reflect

/-- The explicit seven-operation naming algebra equals independent semantic
OD under the listed model/definability/reflection hypotheses.  Individual
primitive graph formulas and OD soundness are proved, not assumed. -/
theorem setGraphNamingOD_eq_semanticOD :
    OperationalOD (RelationalSignature.signature ops)
      (fun i => RelationalSignature.Seed ops isOrdinal (domainGenerator (indices i))) =
      SemanticOD ops.mem isOrdinal := by
  exact DefinableNaming.definableNamingOD_eq_semanticOD sem isOrdinal
    domainGenerator indices marker indexOrdinal domainGraph
    (SetOperationDefinability.seedGraphs_of_semantics sem emptyLaw pairGraph)
    (SetOperationDefinability.operationGraphs_of_semantics sem unionLaw pairGraph)
    markerOrdinal markerIn pairClosed reflect

/-- Strongest hereditary comparison endpoint in this package.  Every
remaining substantial hypothesis is visible in the type; an actual ZF
rank-domain instance and ambient reflection remain to be constructed. -/
theorem setGraphNamingHOD_eq_semanticHOD :
    OperationalHOD ops.mem (RelationalSignature.signature ops)
      (fun i => RelationalSignature.Seed ops isOrdinal (domainGenerator (indices i))) =
      SemanticHOD ops.mem isOrdinal := by
  exact DefinableNaming.definableNamingHOD_eq_semanticHOD sem isOrdinal
    domainGenerator indices marker indexOrdinal domainGraph
    (SetOperationDefinability.seedGraphs_of_semantics sem emptyLaw pairGraph)
    (SetOperationDefinability.operationGraphs_of_semantics sem unionLaw pairGraph)
    markerOrdinal markerIn pairClosed reflect

/-- The recursive accepted-rank hierarchy exhausts semantic HOD if the
supplied ambient rank hierarchy covers all objects. -/
theorem setGraphNamingStages_exhaust_semanticHOD {J : Type w}
    (lt : J → J → Prop) (wf : WellFounded lt)
    (rankCoverage : ∀ x, ∃ a, RankHierarchy.rankStages ops.mem lt wf a x) :
    Hereditary.StageUnion
      (RankHierarchy.namedStages ops.mem lt wf
        (OperationalOD (RelationalSignature.signature ops)
          (fun i => RelationalSignature.Seed ops isOrdinal (domainGenerator (indices i))))) =
      SemanticHOD ops.mem isOrdinal := by
  exact DefinableNaming.definableNamingStages_exhaust_semanticHOD sem isOrdinal
    domainGenerator indices marker indexOrdinal domainGraph
    (SetOperationDefinability.seedGraphs_of_semantics sem emptyLaw pairGraph)
    (SetOperationDefinability.operationGraphs_of_semantics sem unionLaw pairGraph)
    markerOrdinal markerIn pairClosed reflect lt wf rankCoverage

end OperationalUniverses.SetGraphNaming
