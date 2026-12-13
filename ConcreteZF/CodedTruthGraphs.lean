import ConcreteZF.CodedTruthSets

/-!
# Uniform finite graphs for atomic and Boolean truth operations

These formulas work with a variable finite ordinal arity.  The actual arity
is not expanded into a different formula for every n, which is essential for
the uniform finite-trace certificate for Def.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.CodedTruthGraphs

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure QR
open RelationalReflection FiniteTrace FiniteAssignments CodedTruthSets

universe u

theorem comprehensionGraph_relational {n : Nat} (body : Formula (n + 1))
    (a : Assignment ZFSet.{u} n) (S T : ZFSet.{u})
    (hS : RelationalUniverse S) (hT : RelationalUniverse T)
    (hbody : ∀ z, RelationalUniverse z →
      (body.holds QR.zmem RelationalUniverse (extend z a) ↔ z ∈ T)) :
    (comprehensionGraph body).holds QR.zmem RelationalUniverse (extend S a) ↔ S = T := by
  rw [LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hc := relationalUniverse_transitive hS hz
      exact (hbody z hc).mp ((h z hc).mp hz)
    · intro hz
      have hc := relationalUniverse_transitive hT hz
      exact (h z hc).mpr ((hbody z hc).mpr hz)
  · rintro rfl z hz
    exact (hbody z hz).symm

def atomAt (member : Bool) {n : Nat} (graph i j : Fin n) : Formula n :=
  rename (Fin.cases graph (Fin.cases i (fun _ => j))) (atomBody member)

theorem atomAt_holds (member : Bool) {n : Nat} (graph i j : Fin n)
    (a : Assignment ZFSet.{u} n) :
    (atomAt member graph i j).holds QR.zmem RelationalUniverse a ↔
      (atomBody member).holds QR.zmem RelationalUniverse
        (extend (a graph) (extend (a i) (fun _ : Fin 1 => a j))) := by
  rw [atomAt, rename_holds]
  have he : (fun k => a (Fin.cases graph (Fin.cases i (fun _ => j)) k)) =
      extend (a graph) (extend (a i) (fun _ : Fin 1 => a j)) := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) k
  rw [he]

/-- Slots `[assignment, arity, domain, first index, second index]`. -/
def atomStepBody (member : Bool) : Formula 5 :=
  .conj (assignmentAt 0 1 2) (atomAt member 0 3 4)

/-- Slots `[output, arity, domain, first index, second index]`. -/
def atomStepGraph (member : Bool) : Formula 5 :=
  comprehensionGraph (atomStepBody member)

theorem atomStepGraph_relational (member : Bool) (S A : ZFSet.{u})
    (hS : RelationalUniverse S) (hA : RelationalUniverse A)
    (n : Nat) (i j : Fin n) :
    (atomStepGraph member).holds QR.zmem RelationalUniverse
      (extend S (extend (natSet n) (extend A
        (extend (natSet i.val) (fun _ : Fin 1 => natSet j.val))))) ↔
      S = truthSet A (atomFormula member i j) := by
  apply comprehensionGraph_relational _ _ _ _ hS (atomTruth_relational member A hA i j)
  intro s hsC
  rw [atomStepBody, Formula.holds, assignmentAt_holds, atomAt_holds]
  change (assignmentFormula.holds QR.zmem RelationalUniverse
      (extend s (extend (natSet n) (fun _ : Fin 1 => A))) ∧
    (atomBody member).holds QR.zmem RelationalUniverse
      (extend s (extend (natSet i.val) (fun _ : Fin 1 => natSet j.val)))) ↔ _
  rw [assignmentFormula_relational s (natSet n) A hsC
    (finite_in_relationalUniverse _ ⟨n, rfl⟩) hA,
    atomTruth_separation member A hA i j, ZFSet.mem_sep, mem_assignmentSpace]

def intersectionGraph : Formula 3 :=
  comprehensionGraph (.conj (.member 0 1) (.member 0 2))

theorem intersectionGraph_relational (S P Q : ZFSet.{u})
    (hS : RelationalUniverse S) (hP : RelationalUniverse P) (hQ : RelationalUniverse Q) :
    intersectionGraph.holds QR.zmem RelationalUniverse
      (extend S (extend P (fun _ : Fin 1 => Q))) ↔ S = P ∩ Q := by
  apply comprehensionGraph_relational _ _ _ _ hS
    (global_intersection qrHierarchy (hierarchy_directed qrOps rfl) hP hQ)
  intro s _
  exact ZFSet.mem_inter.symm

/-- Slots `[output, arity, domain, input truth set]`. -/
def complementGraph : Formula 4 :=
  comprehensionGraph (.conj (assignmentAt 0 1 2) (.neg (.member 0 3)))

theorem complementGraph_relational (S A : ZFSet.{u})
    (hS : RelationalUniverse S) (hA : RelationalUniverse A)
    (n : Nat) (P : ZFSet.{u}) (hP : RelationalUniverse P) :
    complementGraph.holds QR.zmem RelationalUniverse
      (extend S (extend (natSet n) (extend A (fun _ : Fin 1 => P)))) ↔
      S = assignmentSpace A n \ P := by
  apply comprehensionGraph_relational _ _ _ _ hS
    (global_difference qrHierarchy (hierarchy_directed qrOps rfl)
      (assignmentSpace_relational A hA n) hP)
  intro s hsC
  change ((assignmentAt 0 1 2).holds QR.zmem RelationalUniverse
      (extend s (extend (natSet n) (extend A (fun _ : Fin 1 => P)))) ∧ ¬ s ∈ P) ↔ _
  rw [assignmentAt_holds]
  change (assignmentFormula.holds QR.zmem RelationalUniverse
    (extend s (extend (natSet n) (fun _ : Fin 1 => A))) ∧ ¬ s ∈ P) ↔ _
  rw [assignmentFormula_relational s (natSet n) A hsC
    (finite_in_relationalUniverse _ ⟨n, rfl⟩) hA]
  change (IsAssignment A (natSet n) s ∧ ¬ s ∈ P) ↔
    s ∈ assignmentSpace A n \ P
  rw [ZFSet.mem_sdiff, mem_assignmentSpace]

end OperationalUniverses.ConcreteZF.CodedTruthGraphs
