import ConcreteZF.CodedExistential
import ConcreteZF.OperationalTraceFormula

/-!
# Finite derivations of exactly the local first-order truth sets

States record a finite arity and a set of assignment graphs. Seeds are the
three kinds of atomic truth sets; the inference rules are actual set
intersection, relative complement in the assignment space, and existential
projection. The rules do not quantify over formulas. The equivalence with
truth sets of finite formulas is proved by induction in both directions.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.CodedTruthDerivation

open FormulaCompiler StageClosure QR FiniteTrace FiniteAssignments CodedTruthSets CodedExistential

universe u

def encode (n : Nat) (T : ZFSet.{u}) : ZFSet.{u} := QR.pair (natSet n) T

def state (A : ZFSet.{u}) {n : Nat} (p : Formula n) : ZFSet.{u} :=
  encode n (truthSet A p)

theorem encode_injective {n m : Nat} {S T : ZFSet.{u}}
    (h : encode n S = encode m T) : n = m ∧ S = T := by
  have hp := QR.pair_injective h
  exact ⟨natSet_injective hp.1, hp.2⟩

def Seed (A z : ZFSet.{u}) : Prop :=
  ∃ n : Nat, z = encode n ∅ ∨ ∃ (member : Bool) (i j : Fin n),
    z = state A (atomFormula member i j)

inductive Symbol where
  | conjunction
  | negation
  | existential
  deriving DecidableEq

abbrev arity : Symbol → Nat
  | .conjunction => 2
  | .negation | .existential => 1

def Rule (A : ZFSet.{u}) : (s : Symbol) → (Fin (arity s) → ZFSet.{u}) → ZFSet.{u} → Prop
  | .conjunction, a, z => ∃ (n : Nat) (S T : ZFSet.{u}),
      a 0 = encode n S ∧ a 1 = encode n T ∧ z = encode n (S ∩ T)
  | .negation, a, z => ∃ (n : Nat) (S : ZFSet.{u}),
      a 0 = encode n S ∧ z = encode n (assignmentSpace A n \ S)
  | .existential, a, z => ∃ (n : Nat) (S : ZFSet.{u}),
      a 0 = encode (n + 1) S ∧ z = encode n (projectionSet A n S)

abbrev rules (A : ZFSet.{u}) : RuleSystem ZFSet.{u} where
  Symbol := Symbol
  arity := arity
  rule := Rule A

def symbols : Fin 3 → Symbol :=
  Fin.cases .conjunction (Fin.cases .negation (fun _ => .existential))

theorem symbols_surjective : Function.Surjective symbols := by
  intro s
  cases s with
  | conjunction => exact ⟨0, rfl⟩
  | negation => exact ⟨1, rfl⟩
  | existential => exact ⟨2, rfl⟩

def IsTruthState (A z : ZFSet.{u}) : Prop :=
  ∃ (n : Nat) (p : Formula n), z = state A p

theorem seed_isTruthState {A z : ZFSet.{u}} (hz : Seed A z) : IsTruthState A z := by
  obtain ⟨n, hz | ⟨member, i, j, hz⟩⟩ := hz
  · refine ⟨n, .falsum, ?_⟩
    simpa only [state, truthSet_falsum] using hz
  · exact ⟨n, atomFormula member i j, hz⟩

theorem rule_isTruthState (A : ZFSet.{u}) (s : Symbol)
    (a : Fin (arity s) → ZFSet.{u}) (z : ZFSet.{u})
    (ha : ∀ i, IsTruthState A (a i)) (hr : Rule A s a z) : IsTruthState A z := by
  cases s with
  | conjunction =>
    obtain ⟨n, S, T, hS, hT, hz⟩ := hr
    obtain ⟨m, p, hp⟩ := ha 0
    obtain ⟨k, q, hq⟩ := ha 1
    obtain ⟨hnm, hSp⟩ := encode_injective (hS.symm.trans hp)
    obtain ⟨hnk, hTq⟩ := encode_injective (hT.symm.trans hq)
    subst m
    subst k
    refine ⟨n, .conj p q, ?_⟩
    simpa only [state, truthSet_conj, hSp, hTq] using hz
  | negation =>
    obtain ⟨n, S, hS, hz⟩ := hr
    obtain ⟨m, p, hp⟩ := ha 0
    obtain ⟨hnm, hSp⟩ := encode_injective (hS.symm.trans hp)
    subst m
    refine ⟨n, .neg p, ?_⟩
    simpa only [state, truthSet_neg, hSp] using hz
  | existential =>
    obtain ⟨n, S, hS, hz⟩ := hr
    obtain ⟨m, p, hp⟩ := ha 0
    obtain ⟨hnm, hSp⟩ := encode_injective (hS.symm.trans hp)
    subst m
    refine ⟨n, .existsFirst p, ?_⟩
    simpa only [state, truthSet_exists, hSp] using hz

theorem derivable_isTruthState {A z : ZFSet.{u}}
    (hz : Derivable (rules A) (Seed A) z) : IsTruthState A z := by
  exact derivable_le (rules := rules A) (seed := Seed A) (C := IsTruthState A)
    (fun _ h => seed_isTruthState h) (rule_isTruthState A) z hz

theorem state_derivable (A : ZFSet.{u}) {n : Nat} (p : Formula n) :
    Derivable (rules A) (Seed A) (state A p) := by
  induction p with
  | @falsum n =>
    apply Derivable.basic
    exact ⟨n, Or.inl (by simp only [state, truthSet_falsum])⟩
  | @equal n i j =>
    exact Derivable.basic ⟨n, Or.inr ⟨false, i, j, rfl⟩⟩
  | @member n i j =>
    exact Derivable.basic ⟨n, Or.inr ⟨true, i, j, rfl⟩⟩
  | @conj n p q ihp ihq =>
    apply Derivable.step (rules := rules A) Symbol.conjunction
      (extend (state A p) (fun _ : Fin 1 => state A q))
    · exact ⟨n, truthSet A p, truthSet A q, rfl, rfl,
        by simp only [state, truthSet_conj]⟩
    · intro i
      exact Fin.cases ihp (fun _ => ihq) i
  | @neg n p ih =>
    apply Derivable.step (rules := rules A) Symbol.negation (fun _ : Fin 1 => state A p)
    · exact ⟨n, truthSet A p, rfl, by simp only [state, truthSet_neg]⟩
    · exact fun _ => ih
  | @existsFirst n p ih =>
    apply Derivable.step (rules := rules A) Symbol.existential (fun _ : Fin 1 => state A p)
    · exact ⟨n, truthSet A p, rfl, by simp only [state, truthSet_exists]⟩
    · exact fun _ => ih

theorem derivable_iff_truthState (A z : ZFSet.{u}) :
    Derivable (rules A) (Seed A) z ↔ IsTruthState A z := by
  constructor
  · exact derivable_isTruthState
  · rintro ⟨n, p, rfl⟩
    exact state_derivable A p

/-- A fixed arity can be recovered from the state code, so the theorem
does not confuse truth sets belonging to different finite dimensions. -/
theorem derivable_encode_iff (A T : ZFSet.{u}) (n : Nat) :
    Derivable (rules A) (Seed A) (encode n T) ↔
      ∃ p : Formula n, T = truthSet A p := by
  rw [derivable_iff_truthState]
  constructor
  · rintro ⟨m, p, hp⟩
    obtain ⟨hnm, hT⟩ := encode_injective hp
    subst m
    exact ⟨p, hT⟩
  · rintro ⟨p, rfl⟩
    exact ⟨n, p, rfl⟩

theorem seed_relational (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (z : ZFSet.{u}) (hz : Seed A z) : RelationalUniverse z := by
  obtain ⟨n, rfl | ⟨member, i, j, rfl⟩⟩ := hz
  · exact global_point_pair qrHierarchy (hierarchy_directed qrOps rfl)
      (finite_in_relationalUniverse _ ⟨n, rfl⟩) (global_empty qrHierarchy ⟨0⟩)
  · exact global_point_pair qrHierarchy (hierarchy_directed qrOps rfl)
      (finite_in_relationalUniverse _ ⟨n, rfl⟩) (atomTruth_relational member A hA i j)

theorem rule_relational (A : ZFSet.{u}) (hA : RelationalUniverse A) (s : Symbol)
    (a : Fin (arity s) → ZFSet.{u}) (z : ZFSet.{u})
    (ha : ∀ i, RelationalUniverse (a i)) (hr : Rule A s a z) : RelationalUniverse z := by
  have hdecode {m : Nat} {S t : ZFSet.{u}} (ht : RelationalUniverse t)
      (heq : t = encode m S) : RelationalUniverse S := by
    have h := QRCodedHierarchy.global_snd qrExtras qrPairCoding.supportLaws qrHierarchy ht
    simpa only [heq, encode, qrExtras, QR.snd_pair] using! h
  have henc (n : Nat) (T : ZFSet.{u}) (hT : RelationalUniverse T) :
      RelationalUniverse (encode n T) :=
    global_point_pair qrHierarchy (hierarchy_directed qrOps rfl)
      (finite_in_relationalUniverse _ ⟨n, rfl⟩) hT
  cases s with
  | conjunction =>
    obtain ⟨n, S, T, hS, hT, rfl⟩ := hr
    exact henc n _ (global_intersection qrHierarchy (hierarchy_directed qrOps rfl)
      (hdecode (ha 0) hS) (hdecode (ha 1) hT))
  | negation =>
    obtain ⟨n, S, hS, rfl⟩ := hr
    exact henc n _ (global_difference qrHierarchy (hierarchy_directed qrOps rfl)
      (assignmentSpace_relational A hA n) (hdecode (ha 0) hS))
  | existential =>
    obtain ⟨n, S, hS, rfl⟩ := hr
    exact henc n _ (projectionSet_relational A hA n S (hdecode (ha 0) hS))

end OperationalUniverses.ConcreteZF.CodedTruthDerivation
