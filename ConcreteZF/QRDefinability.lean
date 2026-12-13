import ConcreteZF.QuineRosser
import OperationalUniverses.SetOperationDefinability

/-!
# A parameter-free first-order graph for actual Quine--Rosser pairing

This file constructs finite formula syntax for omega as the least inductive
set, for membership in omega, for the point shift, for the two tags, and for
the pair.  Every formula is interpreted in the actual ZFSet universe and
proved to define the corresponding function.  No first-order definability
assumption is used in the final pairing theorem.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.QR

open FormulaCompiler DefinableClosure SetOperationDefinability

universe u

attribute [local instance] Classical.allZFSetDefinable

abbrev zmem : ZFSet.{u} → ZFSet.{u} → Prop := fun x y => x ∈ y

def orFormula {n : Nat} (p q : Formula n) : Formula n :=
  .neg (.conj (.neg p) (.neg q))

def impFormula {n : Nat} (p q : Formula n) : Formula n :=
  .neg (.conj p (.neg q))

theorem orFormula_holds {U : Type u} (mem : U → U → Prop)
    {n : Nat} (p q : Formula n) (v : Assignment U n) :
    (orFormula p q).holds mem (fun _ => True) v ↔
      p.holds mem (fun _ => True) v ∨ q.holds mem (fun _ => True) v := by
  classical
  simp only [orFormula, Formula.holds, not_and_or, not_not]

theorem impFormula_holds {U : Type u} (mem : U → U → Prop)
    {n : Nat} (p q : Formula n) (v : Assignment U n) :
    (impFormula p q).holds mem (fun _ => True) v ↔
      (p.holds mem (fun _ => True) v → q.holds mem (fun _ => True) v) := by
  classical
  simp only [impFormula, Formula.holds, not_and, not_not]

def predAt (p : Formula 1) {n : Nat} (i : Fin n) : Formula n :=
  rename (fun _ => i) p

theorem predAt_holds {U : Type u} (mem : U → U → Prop)
    (p : Formula 1) {n : Nat} (i : Fin n) (v : Assignment U n) :
    (predAt p i).holds mem (fun _ => True) v ↔
      p.holds mem (fun _ => True) (fun _ => v i) := by
  exact rename_holds mem (fun _ => True) p (fun _ => i) v

def unaryAt (p : Formula 2) {n : Nat} (out input : Fin n) : Formula n :=
  rename (Fin.cases out (fun _ => input)) p

theorem unaryAt_holds {U : Type u} (mem : U → U → Prop) (f : U → U)
    (p : Formula 2)
    (hp : DefinesFunction mem (fun a : Assignment U 1 => f (a 0)) p)
    {n : Nat} (out input : Fin n) (v : Assignment U n) :
    (unaryAt p out input).holds mem (fun _ => True) v ↔ v out = f (v input) := by
  rw [unaryAt, rename_holds]
  have hv : (fun i => v (Fin.cases out (fun _ => input) i)) =
      extend (v out) (fun _ : Fin 1 => v input) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hv]
  exact hp (fun _ => v input) (v out)

def emptyFormula : Formula 1 := forallFormula (.neg (.member 0 1))

theorem emptyFormula_holds (v : Assignment ZFSet.{u} 1) :
    emptyFormula.holds zmem (fun _ => True) v ↔ v 0 = ∅ := by
  rw [emptyFormula, forallFormula_holds]
  change (∀ z : ZFSet.{u}, z ∉ v 0) ↔ v 0 = ∅
  exact (ZFSet.eq_empty _).symm

def successorBody : Formula 2 := orFormula (.equal 0 1) (.member 0 1)

def successorGraph : Formula 2 := comprehensionGraph successorBody

theorem successorGraph_defines : DefinesFunction zmem
    (fun a : Assignment ZFSet.{u} 1 => insert (a 0) (a 0)) successorGraph := by
  intro a y
  rw [successorGraph, comprehensionGraph_holds]
  simp only [successorBody, orFormula_holds, Formula.holds]
  change (∀ z : ZFSet.{u}, z ∈ y ↔ z = a 0 ∨ z ∈ a 0) ↔ y = insert (a 0) (a 0)
  constructor
  · intro h
    exact ZFSet.ext (fun z => (h z).trans ZFSet.mem_insert_iff.symm)
  · rintro rfl z
    exact ZFSet.mem_insert_iff

def InductiveSet (X : ZFSet.{u}) : Prop :=
  (∅ : ZFSet) ∈ X ∧ ∀ x, x ∈ X → insert x x ∈ X

theorem omega_inductive : InductiveSet ZFSet.omega.{u} :=
  ⟨ZFSet.omega_zero, fun _ hx => ZFSet.omega_succ hx⟩

theorem natSet_mem_inductive {X : ZFSet.{u}} (hX : InductiveSet X) (n : Nat) :
    natSet n ∈ X := by
  induction n with
  | zero => exact hX.1
  | succ n ih => exact hX.2 _ ih

theorem omega_least {X : ZFSet.{u}} (hX : InductiveSet X) : ZFSet.omega ⊆ X := by
  intro x hx
  obtain ⟨n, rfl⟩ := (finite_iff_mem_omega x).mpr hx
  exact natSet_mem_inductive hX n

def inductiveFormula : Formula 1 := .conj
  (.existsFirst (.conj (predAt emptyFormula 0) (.member 0 1)))
  (forallFormula (impFormula (.member 0 1)
    (.existsFirst (.conj (unaryAt successorGraph 0 1) (.member 0 2)))))

theorem inductiveFormula_holds (v : Assignment ZFSet.{u} 1) :
    inductiveFormula.holds zmem (fun _ => True) v ↔ InductiveSet (v 0) := by
  simp only [inductiveFormula, Formula.holds, true_and, predAt_holds,
    emptyFormula_holds, forallFormula_holds, impFormula_holds,
    unaryAt_holds zmem (fun x => insert x x) successorGraph successorGraph_defines]
  change ((∃ e : ZFSet.{u}, e = ∅ ∧ e ∈ v 0) ∧
    ∀ x, x ∈ v 0 → ∃ s, s = insert x x ∧ s ∈ v 0) ↔ InductiveSet (v 0)
  constructor
  · rintro ⟨⟨e, rfl, he⟩, h⟩
    refine ⟨he, ?_⟩
    intro x hx
    obtain ⟨s, rfl, hs⟩ := h x hx
    exact hs
  · rintro ⟨he, h⟩
    exact ⟨⟨∅, rfl, he⟩, fun x hx => ⟨insert x x, rfl, h x hx⟩⟩

def omegaFormula : Formula 1 := .conj inductiveFormula
  (forallFormula (impFormula (predAt inductiveFormula 0)
    (forallFormula (impFormula (.member 0 2) (.member 0 1)))))

theorem omegaFormula_holds (v : Assignment ZFSet.{u} 1) :
    omegaFormula.holds zmem (fun _ => True) v ↔ v 0 = ZFSet.omega := by
  simp only [omegaFormula, Formula.holds, inductiveFormula_holds,
    forallFormula_holds, impFormula_holds, predAt_holds]
  change (InductiveSet (v 0) ∧
    ∀ X, InductiveSet X → ∀ x : ZFSet.{u}, x ∈ v 0 → x ∈ X) ↔
      v 0 = ZFSet.omega
  constructor
  · rintro ⟨hv, hmin⟩
    apply ZFSet.ext
    intro x
    exact ⟨hmin ZFSet.omega omega_inductive x, fun hx => omega_least hv hx⟩
  · intro hv
    rw [hv]
    exact ⟨omega_inductive, fun X hX _ hx => omega_least hX hx⟩

def finiteFormula : Formula 1 :=
  .existsFirst (.conj (predAt omegaFormula 0) (.member 1 0))

theorem finiteFormula_holds (v : Assignment ZFSet.{u} 1) :
    finiteFormula.holds zmem (fun _ => True) v ↔ Finite (v 0) := by
  simp only [finiteFormula, Formula.holds, true_and, predAt_holds, omegaFormula_holds]
  change (∃ w : ZFSet.{u}, w = ZFSet.omega ∧ v 0 ∈ w) ↔ Finite (v 0)
  constructor
  · rintro ⟨w, rfl, hx⟩
    exact (finite_iff_mem_omega (v 0)).mpr hx
  · intro hx
    exact ⟨ZFSet.omega, rfl, (finite_iff_mem_omega (v 0)).mp hx⟩

def shiftGraph : Formula 2 := orFormula
  (.conj (predAt finiteFormula 1) (unaryAt successorGraph 0 1))
  (.conj (.neg (predAt finiteFormula 1)) (.equal 0 1))

theorem shiftGraph_defines : DefinesFunction zmem
    (fun a : Assignment ZFSet.{u} 1 => shift (a 0)) shiftGraph := by
  intro a y
  simp only [shiftGraph, orFormula_holds, Formula.holds, predAt_holds,
    finiteFormula_holds,
    unaryAt_holds zmem (fun x => insert x x) successorGraph successorGraph_defines]
  change (Finite (a 0) ∧ y = insert (a 0) (a 0) ∨
    ¬ Finite (a 0) ∧ y = a 0) ↔ y = shift (a 0)
  classical
  by_cases h : Finite (a 0)
  · simp only [h, shift_of_finite h, true_and, not_true_eq_false, false_and, or_false]
  · simp only [h, shift_of_nonfinite h, false_and, not_false_eq_true, true_and, false_or]

def tag0Body : Formula 2 :=
  .existsFirst (.conj (.member 0 2) (unaryAt shiftGraph 1 0))

theorem tag0Body_holds (a : Assignment ZFSet.{u} 1) (z : ZFSet.{u}) :
    tag0Body.holds zmem (fun _ => True) (extend z a) ↔ z ∈ tag0 (a 0) := by
  simp only [tag0Body, Formula.holds, true_and,
    unaryAt_holds zmem shift shiftGraph shiftGraph_defines]
  change (∃ x : ZFSet.{u}, x ∈ a 0 ∧ z = shift x) ↔ z ∈ ZFSet.image shift (a 0)
  simp only [ZFSet.mem_image, eq_comm]

def tag0Graph : Formula 2 := comprehensionGraph tag0Body

theorem tag0Graph_defines : DefinesFunction zmem
    (fun a : Assignment ZFSet.{u} 1 => tag0 (a 0)) tag0Graph := by
  intro a y
  rw [tag0Graph, comprehensionGraph_holds]
  simp only [tag0Body_holds]
  exact ⟨ZFSet.ext, fun h z => h ▸ Iff.rfl⟩

def tag1Body : Formula 2 := orFormula (predAt emptyFormula 0) tag0Body

theorem tag1Body_holds (a : Assignment ZFSet.{u} 1) (z : ZFSet.{u}) :
    tag1Body.holds zmem (fun _ => True) (extend z a) ↔ z ∈ tag1 (a 0) := by
  simp only [tag1Body, orFormula_holds, predAt_holds, emptyFormula_holds,
    tag0Body_holds]
  exact ZFSet.mem_insert_iff.symm

def tag1Graph : Formula 2 := comprehensionGraph tag1Body

theorem tag1Graph_defines : DefinesFunction zmem
    (fun a : Assignment ZFSet.{u} 1 => tag1 (a 0)) tag1Graph := by
  intro a y
  rw [tag1Graph, comprehensionGraph_holds]
  simp only [tag1Body_holds]
  exact ⟨ZFSet.ext, fun h z => h ▸ Iff.rfl⟩

def pairBody : Formula 3 := orFormula
  (.existsFirst (.conj (.member 0 2) (unaryAt tag0Graph 1 0)))
  (.existsFirst (.conj (.member 0 3) (unaryAt tag1Graph 1 0)))

theorem pairBody_holds (a : Assignment ZFSet.{u} 2) (z : ZFSet.{u}) :
    pairBody.holds zmem (fun _ => True) (extend z a) ↔ z ∈ pair (a 0) (a 1) := by
  simp only [pairBody, orFormula_holds, Formula.holds, true_and,
    unaryAt_holds zmem tag0 tag0Graph tag0Graph_defines,
    unaryAt_holds zmem tag1 tag1Graph tag1Graph_defines]
  exact (mem_pair (a 0) (a 1) z).symm

def pairGraph : Formula 3 := comprehensionGraph pairBody

theorem pairGraph_defines : DefinesFunction zmem
    (fun a : Assignment ZFSet.{u} 2 => pair (a 0) (a 1)) pairGraph := by
  intro a y
  rw [pairGraph, comprehensionGraph_holds]
  simp only [pairBody_holds]
  exact ⟨ZFSet.ext, fun h z => h ▸ Iff.rfl⟩

/-- Actual QR pairing has a parameter-free finite first-order graph.  No
graph witness or ordinal-definability closure is an input to this theorem. -/
theorem pair_firstOrderDefinable : FirstOrderDefinable zmem
    (fun a : Assignment ZFSet.{u} 2 => pair (a 0) (a 1)) :=
  ⟨pairGraph, pairGraph_defines⟩

end OperationalUniverses.ConcreteZF.QR
