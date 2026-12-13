import ConcreteZF.CodedTruthSets
import ConcreteZF.AssignmentExtension

/-!
# Existential projection of set-coded truth sets

A uniform finite formula recognizes the graph-prepending operation used for
existential quantification.  Separating its projection from the full finite
assignment space gives an actual set in the relational universe for every
input relation.  Induction now places every local formula truth set there.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.CodedExistential

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure QR
open RelationalReflection FiniteTrace FiniteAssignments AssignmentExtension CodedTruthSets

universe u

def projectionSet (A : ZFSet.{u}) (n : Nat) (P : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun s => ∃ a : Assignment ZFSet.{u} n,
    TupleIn (fun x => x ∈ A) a ∧ s = assignmentGraph a ∧
      ∃ x, x ∈ A ∧ assignmentGraph (extend x a) ∈ P) (assignmentSpace A n)

theorem graph_mem_projectionSet (A : ZFSet.{u}) (n : Nat) (P : ZFSet.{u})
    (a : Assignment ZFSet.{u} n) (ha : TupleIn (fun x => x ∈ A) a) :
    assignmentGraph a ∈ projectionSet A n P ↔
      ∃ x, x ∈ A ∧ assignmentGraph (extend x a) ∈ P := by
  rw [projectionSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, b, hb, heq, hp⟩
    have hab := assignmentGraph_injective heq
    exact hab ▸ hp
  · intro hp
    exact ⟨(mem_assignmentSpace A _ n).mpr (assignmentGraph_isAssignment A a ha),
      a, ha, rfl, hp⟩

theorem projectionSet_subset_space (A : ZFSet.{u}) (n : Nat) (P : ZFSet.{u}) :
    projectionSet A n P ⊆ assignmentSpace A n := by
  intro s hs
  exact (ZFSet.mem_sep.mp hs).1

theorem truthSet_exists (A : ZFSet.{u}) {n : Nat} (p : Formula (n + 1)) :
    truthSet A (.existsFirst p) = projectionSet A n (truthSet A p) := by
  apply supported_ext A n _ _ (truthSet_subset_space A _)
    (projectionSet_subset_space A n _)
  intro a ha
  rw [graph_mem_truthSet, graph_mem_projectionSet A n _ a ha]
  simp only [ha, true_and, Formula.holds]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [graph_mem_truthSet]
  exact ⟨fun hp => ⟨tupleIn_extend_iff.mpr ⟨hx, ha⟩, hp⟩, And.right⟩

/-- Free coordinates [old graph, A, old arity, input truth set]. -/
def projectionBody : Formula 4 :=
  .existsFirst (.existsFirst (.existsFirst
    (.conj (unaryAt successorGraph 2 5)
      (.conj (.member 1 6) (.conj (.member 0 4)
        (.conj (assignmentAt 1 2 4) (extensionAt 3 1 0 5 4)))))))

theorem projectionBody_graph (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (n : Nat) (P : ZFSet.{u}) (a : Assignment ZFSet.{u} n)
    (ha : TupleIn (fun x => x ∈ A) a) :
    projectionBody.holds QR.zmem RelationalUniverse
      (extend (assignmentGraph a) (extend A (extend (natSet n) (fun _ : Fin 1 => P)))) ↔
      ∃ x, x ∈ A ∧ assignmentGraph (extend x a) ∈ P := by
  simp only [projectionBody, Formula.holds, LocalFormula.unaryAt_holds,
    assignmentAt_holds, extensionAt_holds]
  have hn : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
  constructor
  · rintro ⟨m, hmC, t, htC, x, hxC, hm, htP, hxA, ht, hext⟩
    have hm' := (QR.ClassLocal.successorGraph_local
      (fun _ hy _ hz => relationalUniverse_transitive hy hz) hn hmC).mp hm
    change m = natSet (n + 1) at hm'
    subst m
    have ht' := (assignmentFormula_relational t (natSet (n + 1)) A htC hmC hA).mp ht
    obtain ⟨b, hb, rfl⟩ := (isAssignment_iff_graph A t).mp ht'
    have hext' := (extensionFormula_graph A hA a b ha hb x hxA).mp hext
    exact ⟨x, hxA, hext' ▸ htP⟩
  · rintro ⟨x, hxA, htP⟩
    have hmC : RelationalUniverse (natSet.{u} (n + 1)) :=
      finite_in_relationalUniverse _ ⟨n + 1, rfl⟩
    have hb : TupleIn (fun y => y ∈ A) (extend x a) := tupleIn_extend_iff.mpr ⟨hxA, ha⟩
    have htC := assignmentGraph_relational (extend x a)
      (fun i => relationalUniverse_transitive hA (hb i))
    refine ⟨natSet (n + 1), hmC, assignmentGraph (extend x a), htC,
      x, relationalUniverse_transitive hA hxA, ?_, htP, hxA, ?_, ?_⟩
    · exact (QR.ClassLocal.successorGraph_local
        (fun _ hy _ hz => relationalUniverse_transitive hy hz) hn hmC).mpr rfl
    · exact (assignmentFormula_relational _ _ A htC hmC hA).mpr
        (assignmentGraph_isAssignment A (extend x a) hb)
    · exact (extensionFormula_graph A hA a (extend x a) ha hb x hxA).mpr rfl

theorem projectionSet_separation (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (n : Nat) (P : ZFSet.{u}) :
    projectionSet A n P = ZFSet.sep
      (fun s => projectionBody.holds QR.zmem RelationalUniverse
        (extend s (extend A (extend (natSet n) (fun _ : Fin 1 => P)))))
      (assignmentSpace A n) := by
  apply supported_ext A n _ _ (projectionSet_subset_space A n P) ?_
  · intro a ha
    have hag : assignmentGraph a ∈ assignmentSpace A n :=
      (mem_assignmentSpace A _ n).mpr (assignmentGraph_isAssignment A a ha)
    rw [graph_mem_projectionSet A n P a ha, ZFSet.mem_sep,
      projectionBody_graph A hA n P a ha]
    exact ⟨fun h => ⟨hag, h⟩, And.right⟩
  · intro s hs
    exact (ZFSet.mem_sep.mp hs).1

theorem projectionSet_relational (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (n : Nat) (P : ZFSet.{u}) (hP : RelationalUniverse P) :
    RelationalUniverse (projectionSet A n P) := by
  rw [projectionSet_separation A hA n P]
  exact separation projectionBody (extend A (extend (natSet n) (fun _ : Fin 1 => P)))
    (tupleIn_extend_iff.mpr ⟨hA, tupleIn_extend_iff.mpr
      ⟨finite_in_relationalUniverse _ ⟨n, rfl⟩, fun _ => hP⟩⟩)
    (assignmentSpace A n) (assignmentSpace_relational A hA n)

theorem truthSet_relational (A : ZFSet.{u}) (hA : RelationalUniverse A)
    {n : Nat} (p : Formula n) : RelationalUniverse (truthSet A p) := by
  induction p with
  | falsum =>
    rw [truthSet_falsum]
    exact finite_in_relationalUniverse _ finite_empty
  | equal i j => exact atomTruth_relational false A hA i j
  | member i j => exact atomTruth_relational true A hA i j
  | conj p q ihp ihq =>
    rw [truthSet_conj]
    exact global_intersection qrHierarchy (hierarchy_directed qrOps rfl) ihp ihq
  | neg p ih =>
    rw [truthSet_neg]
    exact global_difference qrHierarchy (hierarchy_directed qrOps rfl)
      (assignmentSpace_relational A hA _) ih
  | existsFirst p ih =>
    rw [truthSet_exists]
    exact projectionSet_relational A hA _ _ ih

/-- Uniform first-order graph of the existential truth-set operation. -/
def projectionStepGraph : Formula 4 :=
  comprehensionGraph (.conj (assignmentAt 0 2 1) projectionBody)

theorem projectionStepGraph_relational (S A : ZFSet.{u})
    (hS : RelationalUniverse S) (hA : RelationalUniverse A)
    (n : Nat) (P : ZFSet.{u}) (hP : RelationalUniverse P) :
    projectionStepGraph.holds QR.zmem RelationalUniverse
      (extend S (extend A (extend (natSet n) (fun _ : Fin 1 => P)))) ↔
      S = projectionSet A n P := by
  rw [projectionStepGraph, LocalFormula.comprehension_holds]
  have hn : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
  have hproj := projectionSet_relational A hA n P hP
  constructor
  · intro h
    apply ZFSet.ext
    intro s
    constructor
    · intro hs
      have hsC := relationalUniverse_transitive hS hs
      obtain ⟨hassign, hp⟩ := (h s hsC).mp hs
      rw [assignmentAt_holds] at hassign
      have hsAssign := (assignmentFormula_relational s _ A hsC hn hA).mp hassign
      obtain ⟨a, ha, rfl⟩ := (isAssignment_iff_graph A s).mp hsAssign
      exact (graph_mem_projectionSet A n P a ha).mpr
        ((projectionBody_graph A hA n P a ha).mp hp)
    · intro hs
      have hsC := relationalUniverse_transitive hproj hs
      obtain ⟨a, ha, rfl⟩ := (isAssignment_iff_graph A s).mp
        ((mem_assignmentSpace A s n).mp (projectionSet_subset_space A n P hs))
      apply (h _ hsC).mpr
      constructor
      · rw [assignmentAt_holds]
        exact (assignmentFormula_relational _ _ A hsC hn hA).mpr
          (assignmentGraph_isAssignment A a ha)
      · exact (projectionBody_graph A hA n P a ha).mpr
          ((graph_mem_projectionSet A n P a ha).mp hs)
  · rintro rfl s hsC
    constructor
    · intro hs
      obtain ⟨a, ha, rfl⟩ := (isAssignment_iff_graph A s).mp
        ((mem_assignmentSpace A s n).mp (projectionSet_subset_space A n P hs))
      constructor
      · rw [assignmentAt_holds]
        exact (assignmentFormula_relational _ _ A hsC hn hA).mpr
          (assignmentGraph_isAssignment A a ha)
      · exact (projectionBody_graph A hA n P a ha).mpr
          ((graph_mem_projectionSet A n P a ha).mp hs)
    · rintro ⟨hassign, hp⟩
      rw [assignmentAt_holds] at hassign
      obtain ⟨a, ha, rfl⟩ := (isAssignment_iff_graph A s).mp
        ((assignmentFormula_relational s _ A hsC hn hA).mp hassign)
      exact (graph_mem_projectionSet A n P a ha).mpr
        ((projectionBody_graph A hA n P a ha).mp hp)

end OperationalUniverses.ConcreteZF.CodedExistential
