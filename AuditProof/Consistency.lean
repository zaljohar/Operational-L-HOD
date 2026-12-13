import AuditProof.Calculus
import ConcreteZF

/-! Syntactic conservativity of the operational naming extension.
The base language has membership, equality and one unary symbol for each
reference class below. Its expansion retains them and adds their operational
counterparts along with the two directions of each comparison. -/
namespace ComparisonLogic
open OperationalUniverses.ConcreteZF
universe u
inductive Key : Type (u+1) where
  | constructible
  | od
  | hod
  | stage (α : Ordinal.{u})
  | hereditaryUnion

def reference : Key.{u} → ZFSet.{u} → Prop
  | .constructible => Constructibility.Constructible
  | .od => OD
  | .hod => HOD
  | .stage α => fun x => x ∈ _root_.ConcreteZF.rankDomain α ∧ HOD x
  | .hereditaryUnion => HOD

def operational : Key.{u} → ZFSet.{u} → Prop
  | .constructible => fun x => ∃ α, x ∈ R qrOps α
  | .od => NamedOD
  | .hod => NamedHOD
  | .stage α => fun x => x ∈ HStage α
  | .hereditaryUnion => fun x => ∃ α, x ∈ HStage α

def expanded (k : Bool × Key.{u}) : ZFSet.{u} → Prop :=
  if k.1 then operational k.2 else reference k.2

theorem interpretation (k : Key.{u}) : operational k = reference k := by
  cases k with
  | constructible => exact funext fun x => propext (exists_R_iff_constructible x)
  | od => exact namedOD_eq_OD
  | hod => exact namedHOD_eq_HOD
  | stage α => exact funext fun x => propext (mem_HStage_iff α x)
  | hereditaryUnion => exact funext fun x => propext (exists_HStage_iff_HOD x)

def member (x y : ZFSet.{u}) := x ∈ y

/-- The full first-order theory of the reference structure, with open
formulas read universally. The calculus itself has no semantic proof rule. -/
def baseTheory : Theory Key.{u} := fun {_} p => ∀ ρ, val member reference ρ p
abbrev targetTheory : Theory (Bool × Key.{u}) := Extension baseTheory

theorem target_model : Models member expanded targetTheory.{u} :=
  extension_model member reference (fun h => h) expanded (fun _ => rfl) interpretation

theorem target_consistent : Consistent targetTheory.{u} :=
  consistent_of_model member expanded target_model

/-- Uniform in the base axioms. Neither direction assumes a model. -/
theorem syntactic_transfer (T : Theory Key.{u}) :
    Consistent T ↔ Consistent (Extension T) := (equiconsistent T).symm

theorem concrete_consistency :
    Consistent baseTheory.{u} ∧ Consistent targetTheory.{u} :=
  ⟨(syntactic_transfer baseTheory).mpr target_consistent, target_consistent⟩
end ComparisonLogic
