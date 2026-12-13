import ConcreteZF.OperationalInstance
import ConcreteZF.RankDomainDefinability
import ConcreteZF.AcceptedHierarchy
import OperationalUniverses.DefinableNaming
import OperationalUniverses.SetOperationDefinability

/-!
# Complete operational OD and HOD comparisons in the ZFSet universe

Both reference classes use independent finite first-order formula semantics
and actual von Neumann ordinal parameters.  The operational classes use the
explicit seven-operation signature and the actual V_theta domains for limit
theta, with ordinal singleton seeds only.

Every previously displayed operation, coding, first-order definability,
rank-domain, reflection and coverage premise is discharged.  No mathematical
hypotheses remain in the two comparison theorems below.
-/

noncomputable section
open scoped ZFSet
namespace OperationalUniverses.ConcreteZF

universe u

abbrev OD (x : ZFSet.{u}) : Prop :=
  OrdinalDefinability.SemanticOD (fun a b => a ∈ b) ZFSet.IsOrdinal x

abbrev HOD (x : ZFSet.{u}) : Prop :=
  OrdinalDefinability.SemanticHOD (fun a b => a ∈ b) ZFSet.IsOrdinal x

theorem naming_seed_sound : ∀ (θ : NamingIndex.{u}) (x : ZFSet.{u}),
    namingSeed θ x → OD x := by
  exact DefinableNaming.seed_semantic_sound ZFSet.IsOrdinal namingBase
    (SetOperationDefinability.seedGraphs_of_semantics qrPairCoding.faithfulSemantics
      ZFSet.notMem_empty QR.pair_firstOrderDefinable)
    (fun θ => _root_.ConcreteZF.RankDomainDefinability.rankDomain_semanticOD θ.1)

theorem naming_operation_sound :
    Closed (RelationalSignature.signature qrOps.{u}) OD := by
  exact DefinableNaming.operation_sound ZFSet.IsOrdinal
    (SetOperationDefinability.operationGraphs_of_semantics qrPairCoding.faithfulSemantics
      (fun _ _ => ZFSet.mem_sUnion) QR.pair_firstOrderDefinable)

/-- Actual ordinal-seeded relational generation is exactly semantic OD. -/
theorem namedOD_eq_OD : NamedOD.{u} = OD := by
  exact ActualNaming.namingOD_eq_semanticOD qrPairCoding.faithfulSemantics
    ZFSet.IsOrdinal namingBase (fun _ => ∅)
    (fun _ => ZFSet.isOrdinal_empty)
    (fun θ => QR.empty_mem_rankDomain θ.2)
    (fun θ {_ _} ha hb => QR.pair_mem_rankDomain θ.2 ha hb)
    (_root_.ConcreteZF.Reflection.reflectsOrdinalDefinitions_rankDomains ZFSet.IsOrdinal)
    naming_seed_sound naming_operation_sound

/-- The hereditary operational class is exactly semantic HOD. -/
theorem namedHOD_eq_HOD : NamedHOD.{u} = HOD := by
  unfold NamedHOD OrdinalDefinability.OperationalHOD
  unfold HOD OrdinalDefinability.SemanticHOD
  exact congrArg (Hereditary.Her (fun x y : ZFSet.{u} => x ∈ y)) namedOD_eq_OD

/-- An actual set-valued hereditary naming hierarchy, defined without using
the reference predicate HOD. -/
def HStage (α : Ordinal.{u}) : ZFSet.{u} := acceptedStage NamedOD α

theorem HStage_zero : HStage (0 : Ordinal.{u}) = ∅ := acceptedStage_zero NamedOD

theorem HStage_succ (α : Ordinal.{u}) :
    HStage (Order.succ α) = (ZFSet.powerset (HStage α)).sep NamedOD :=
  acceptedStage_succ NamedOD α

theorem HStage_limit (δ : Ordinal.{u}) (hδ : Order.IsSuccLimit δ) :
    HStage δ = ⋃₀ ZFSet.range (fun β : Set.Iio δ => HStage β.1) :=
  acceptedStage_limit NamedOD δ hδ

/-- Exact concrete stage comparison: H_alpha = V_alpha intersect HOD. -/
theorem mem_HStage_iff (α : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ HStage α ↔ x ∈ _root_.ConcreteZF.rankDomain α ∧ HOD x := by
  change x ∈ acceptedStage NamedOD α ↔ _
  rw [mem_acceptedStage_iff, namedOD_eq_OD]
  rfl

/-- The union of the actual operational hereditary stages is exactly HOD.
This has no reflection, coverage, coding or model-interface hypotheses. -/
theorem exists_HStage_iff_HOD (x : ZFSet.{u}) :
    (∃ α : Ordinal.{u}, x ∈ HStage α) ↔ HOD x := by
  change (∃ α : Ordinal.{u}, x ∈ acceptedStage NamedOD α) ↔ _
  rw [acceptedStage_exhausts, namedOD_eq_OD]
  rfl

end OperationalUniverses.ConcreteZF
