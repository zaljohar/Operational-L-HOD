import AuditProof
open ComparisonLogic
namespace SourceAudit
open OperationalUniverses.ConcreteZF
universe u
theorem full : True →
    (RelationalUniverse.{u} = Constructibility.Constructible) ∧
    (∀ x : ZFSet.{u}, (∃ α : Ordinal.{u}, x ∈ R qrOps α) ↔ Constructibility.Constructible x) ∧
    (NamedOD.{u} = OD) ∧
    (NamedHOD.{u} = HOD) ∧
    (∀ (α : Ordinal.{u}) (x : ZFSet.{u}), x ∈ HStage α ↔ x ∈ _root_.ConcreteZF.rankDomain α ∧ HOD x) ∧
    (∀ x : ZFSet.{u}, (∃ α : Ordinal.{u}, x ∈ HStage α) ↔ HOD x) ∧
    (∀ α : Ordinal.{u}, Constructibility.Constructible (R qrOps α)) ∧
    (∀ α : Ordinal.{u}, RelationalUniverse (Constructibility.L α)) ∧
    (∀ T : Theory Key.{u}, Consistent T ↔ Consistent (Extension T)) ∧
    (∀ (T : Theory Key.{u}) {n : Nat} (p : F Key.{u} n),
      Der (Extension T) [] (tr (fun k => (false,k)) p) ↔ Der T [] p) ∧
    Models member expanded targetTheory.{u} ∧
    (Consistent baseTheory.{u} ∧ Consistent targetTheory.{u}) :=
  fun _ => ⟨relationalUniverse_eq_constructible, exists_R_iff_constructible,
   namedOD_eq_OD, namedHOD_eq_HOD, mem_HStage_iff, exists_HStage_iff_HOD,
   R_stage_constructible, L_stage_relational, syntactic_transfer,
   fun T {_} p => conservative T p, target_model, concrete_consistency⟩
#print axioms full
end SourceAudit
