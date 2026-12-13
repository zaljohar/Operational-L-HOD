import OperationalUniverses.FormulaCompiler

/-!
# Finite-fragment reflection from witness bounds

This is the logical induction used by the concrete rank reflection proof.
Witness bounds concern ambient existential witnesses for the finitely many
subformulas.  The later concrete module constructs these bounds by taking
ordinal suprema over small rank domains, and then iterates them through omega.
-/

namespace ConcreteZF.ReflectionLogic

open OperationalUniverses.FormulaCompiler

universe u

/-- A witness bound for every existential subformula of the given formula. -/
def BoundedWitnesses {U : Type u} (mem : U → U → Prop)
    (D E : U → Prop) : {n : Nat} → Formula n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .member _ _ => True
  | _, .conj p q => BoundedWitnesses mem D E p ∧ BoundedWitnesses mem D E q
  | _, .neg p => BoundedWitnesses mem D E p
  | _, .existsFirst p =>
      (∀ v, TupleIn D v →
        (∃ x, p.holds mem (fun _ => True) (extend x v)) →
        ∃ x, E x ∧ p.holds mem (fun _ => True) (extend x v)) ∧
      BoundedWitnesses mem D E p

theorem boundedWitnesses_mono_target {U : Type u} (mem : U → U → Prop)
    {D E E' : U → Prop} (hEE' : ∀ x, E x → E' x)
    {n : Nat} (p : Formula n) :
    BoundedWitnesses mem D E p → BoundedWitnesses mem D E' p := by
  induction p with
  | falsum => exact id
  | equal i j => exact id
  | member i j => exact id
  | conj p q ihp ihq => exact fun h => ⟨ihp h.1, ihq h.2⟩
  | neg p ih => exact ih
  | existsFirst p ih =>
    intro h
    refine ⟨?_, ih h.2⟩
    intro v hv hex
    obtain ⟨x, hx, hp⟩ := h.1 v hv hex
    exact ⟨x, hEE' x hx, hp⟩

/-- The usual finite-fragment Tarski--Vaught induction. -/
theorem reflects_of_boundedWitnesses {U : Type u} (mem : U → U → Prop)
    (D : U → Prop) {n : Nat} (p : Formula n)
    (h : BoundedWitnesses mem D D p) (v : Assignment U n)
    (hv : TupleIn D v) :
    p.holds mem D v ↔ p.holds mem (fun _ => True) v := by
  induction p with
  | falsum => rfl
  | equal i j => rfl
  | member i j => rfl
  | conj p q ihp ihq => exact and_congr (ihp h.1 v hv) (ihq h.2 v hv)
  | neg p ih => exact not_congr (ih h v hv)
  | existsFirst p ih =>
    constructor
    · rintro ⟨x, hx, hp⟩
      exact ⟨x, True.intro, (ih h.2 (extend x v)
        (tupleIn_extend_iff.mpr ⟨hx, hv⟩)).mp hp⟩
    · rintro ⟨x, _, hp⟩
      obtain ⟨y, hy, hpy⟩ := h.1 v hv ⟨x, hp⟩
      exact ⟨y, hy, (ih h.2 (extend y v)
        (tupleIn_extend_iff.mpr ⟨hy, hv⟩)).mpr hpy⟩

def unionDomains {U : Type u} (D : Nat → U → Prop) : U → Prop :=
  fun x => ∃ k, D k x

/-- A finite tuple in an increasing union is already in one member. -/
theorem finite_tuple_in_one_stage {U : Type u} (D : Nat → U → Prop)
    (hmono : ∀ {k l}, k ≤ l → ∀ x, D k x → D l x)
    {n : Nat} (v : Assignment U n) (hv : TupleIn (unionDomains D) v) :
    ∃ k, TupleIn (D k) v := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := hv 0
    obtain ⟨l, hl⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    refine ⟨max k l, ?_⟩
    intro i
    exact Fin.cases
      (hmono (Nat.le_max_left k l) _ hk)
      (fun j => hmono (Nat.le_max_right k l) _ (hl j)) i

/-- Bounds into the next stage yield witness closure in the union. -/
theorem union_boundedWitnesses {U : Type u} (mem : U → U → Prop)
    (D : Nat → U → Prop)
    (hmono : ∀ {k l}, k ≤ l → ∀ x, D k x → D l x)
    {n : Nat} (p : Formula n)
    (h : ∀ k, BoundedWitnesses mem (D k) (D (k + 1)) p) :
    BoundedWitnesses mem (unionDomains D) (unionDomains D) p := by
  induction p with
  | falsum => trivial
  | equal i j => trivial
  | member i j => trivial
  | conj p q ihp ihq => exact ⟨ihp (fun k => (h k).1), ihq (fun k => (h k).2)⟩
  | neg p ih => exact ih h
  | existsFirst p ih =>
    refine ⟨?_, ih (fun k => (h k).2)⟩
    intro v hv hex
    obtain ⟨k, hk⟩ := finite_tuple_in_one_stage D hmono v hv
    obtain ⟨x, hx, hp⟩ := (h k).1 v hk hex
    exact ⟨x, ⟨k + 1, hx⟩, hp⟩

theorem reflects_in_union {U : Type u} (mem : U → U → Prop)
    (D : Nat → U → Prop)
    (hmono : ∀ {k l}, k ≤ l → ∀ x, D k x → D l x)
    {n : Nat} (p : Formula n)
    (h : ∀ k, BoundedWitnesses mem (D k) (D (k + 1)) p)
    (v : Assignment U n) (hv : TupleIn (unionDomains D) v) :
    p.holds mem (unionDomains D) v ↔ p.holds mem (fun _ => True) v :=
  reflects_of_boundedWitnesses mem (unionDomains D) p
    (union_boundedWitnesses mem D hmono p h) v hv

end ConcreteZF.ReflectionLogic
