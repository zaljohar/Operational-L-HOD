import ConcreteZF.FiniteAssignments

/-!
# Truth sets of set-coded finite assignments

This file constructs the sets of finite assignment graphs satisfying a local
formula.  Atomic truth is expressed by uniform first-order formulas; Boolean
truth operations and existential extension are then set operations on these
graphs.  These are the semantic values used by finite evaluation traces.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.CodedTruthSets

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure QR
open RelationalReflection FiniteTrace FiniteAssignments

universe u

def truthSet (A : ZFSet.{u}) {n : Nat} (p : Formula n) : ZFSet.{u} :=
  ZFSet.sep (fun s => ∃ a : Assignment ZFSet.{u} n,
    TupleIn (fun x => x ∈ A) a ∧ s = assignmentGraph a ∧
      p.holds QR.zmem (fun x => x ∈ A) a) (assignmentSpace A n)

theorem mem_truthSet (A : ZFSet.{u}) {n : Nat} (p : Formula n) (s : ZFSet.{u}) :
    s ∈ truthSet A p ↔ ∃ a : Assignment ZFSet.{u} n,
      TupleIn (fun x => x ∈ A) a ∧ s = assignmentGraph a ∧
        p.holds QR.zmem (fun x => x ∈ A) a := by
  rw [truthSet, ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨a, ha, rfl, hp⟩
    exact ⟨(mem_assignmentSpace A _ n).mpr (assignmentGraph_isAssignment A a ha),
      a, ha, rfl, hp⟩

theorem graph_mem_truthSet (A : ZFSet.{u}) {n : Nat} (p : Formula n)
    (a : Assignment ZFSet.{u} n) :
    assignmentGraph a ∈ truthSet A p ↔
      TupleIn (fun x => x ∈ A) a ∧ p.holds QR.zmem (fun x => x ∈ A) a := by
  rw [mem_truthSet]
  constructor
  · rintro ⟨b, hb, heq, hp⟩
    have hab : a = b := assignmentGraph_injective heq
    exact hab ▸ ⟨hb, hp⟩
  · rintro ⟨ha, hp⟩
    exact ⟨a, ha, rfl, hp⟩

theorem truthSet_subset_space (A : ZFSet.{u}) {n : Nat} (p : Formula n) :
    truthSet A p ⊆ assignmentSpace A n := by
  intro s hs
  exact (ZFSet.mem_sep.mp hs).1

theorem supported_ext (A : ZFSet.{u}) (n : Nat) (S T : ZFSet.{u})
    (hS : S ⊆ assignmentSpace A n) (hT : T ⊆ assignmentSpace A n)
    (h : ∀ a : Assignment ZFSet.{u} n, TupleIn (fun x => x ∈ A) a →
      (assignmentGraph a ∈ S ↔ assignmentGraph a ∈ T)) : S = T := by
  apply ZFSet.ext
  intro s
  constructor
  · intro hs
    obtain ⟨a, ha, rfl⟩ := (isAssignment_iff_graph A s).mp
      ((mem_assignmentSpace A s n).mp (hS hs))
    exact (h a ha).mp hs
  · intro hs
    obtain ⟨a, ha, rfl⟩ := (isAssignment_iff_graph A s).mp
      ((mem_assignmentSpace A s n).mp (hT hs))
    exact (h a ha).mpr hs

theorem truthSet_falsum (A : ZFSet.{u}) (n : Nat) :
    truthSet A (.falsum : Formula n) = ∅ := by
  apply ZFSet.ext
  intro s
  rw [mem_truthSet]
  simp only [Formula.holds, and_false, exists_false, ZFSet.notMem_empty]

theorem truthSet_conj (A : ZFSet.{u}) {n : Nat} (p q : Formula n) :
    truthSet A (.conj p q) = truthSet A p ∩ truthSet A q := by
  apply supported_ext A n _ _ (truthSet_subset_space A _) ?_
  · intro a ha
    rw [ZFSet.mem_inter, graph_mem_truthSet, graph_mem_truthSet, graph_mem_truthSet]
    simp only [ha, true_and, Formula.holds]
  · intro s hs
    exact truthSet_subset_space A p (ZFSet.mem_inter.mp hs).1

theorem truthSet_neg (A : ZFSet.{u}) {n : Nat} (p : Formula n) :
    truthSet A (.neg p) = assignmentSpace A n \ truthSet A p := by
  apply supported_ext A n _ _ (truthSet_subset_space A _) ?_
  · intro a ha
    have hag : assignmentGraph a ∈ assignmentSpace A n :=
      (mem_assignmentSpace A _ n).mpr (assignmentGraph_isAssignment A a ha)
    rw [ZFSet.mem_sdiff, graph_mem_truthSet, graph_mem_truthSet]
    simp only [ha, hag, true_and, Formula.holds]
  · intro s hs
    exact (ZFSet.mem_sdiff.mp hs).1

def atomRel (member : Bool) (x y : ZFSet.{u}) : Prop := if member then x ∈ y else x = y

def atomFormula (member : Bool) {n : Nat} (i j : Fin n) : Formula n :=
  if member then .member i j else .equal i j

def atomBody (member : Bool) : Formula 3 :=
  .existsFirst (.existsFirst (.conj (valueAt 2 3 1)
    (.conj (valueAt 2 4 0) (if member then .member 1 0 else .equal 1 0))))

theorem atomBody_graph (member : Bool) (A : ZFSet.{u}) (hA : RelationalUniverse A)
    {n : Nat} (a : Assignment ZFSet.{u} n) (ha : TupleIn (fun x => x ∈ A) a)
    (i j : Fin n) :
    (atomBody member).holds QR.zmem RelationalUniverse
      (extend (assignmentGraph a) (extend (natSet i.val) (fun _ : Fin 1 => natSet j.val))) ↔
      atomRel member (a i) (a j) := by
  have hag : RelationalUniverse (assignmentGraph a) :=
    assignmentGraph_relational a (fun k => relationalUniverse_transitive hA (ha k))
  have hi : RelationalUniverse (natSet.{u} i.val) := finite_in_relationalUniverse _ ⟨i.val, rfl⟩
  have hj : RelationalUniverse (natSet.{u} j.val) := finite_in_relationalUniverse _ ⟨j.val, rfl⟩
  have hunfold : (atomBody member).holds QR.zmem RelationalUniverse
      (extend (assignmentGraph a) (extend (natSet i.val) (fun _ : Fin 1 => natSet j.val))) ↔
      ∃ x, RelationalUniverse x ∧ ∃ y, RelationalUniverse y ∧
        QR.pair (natSet i.val) x ∈ assignmentGraph a ∧
        QR.pair (natSet j.val) y ∈ assignmentGraph a ∧ atomRel member x y := by
    simp only [atomBody, Formula.holds]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    rw [valueAt_relational _ _ _ _ hag hi hx, valueAt_relational _ _ _ _ hag hj hy]
    cases member <;> rfl
  rw [hunfold]
  constructor
  · rintro ⟨x, _, y, _, hx, hy, hrel⟩
    have hx' := (pair_mem_assignmentGraph a i x).mp hx
    have hy' := (pair_mem_assignmentGraph a j y).mp hy
    exact hx' ▸ hy' ▸ hrel
  · intro hrel
    exact ⟨a i, relationalUniverse_transitive hA (ha i),
      a j, relationalUniverse_transitive hA (ha j),
      (pair_mem_assignmentGraph a i (a i)).mpr rfl,
      (pair_mem_assignmentGraph a j (a j)).mpr rfl, hrel⟩

theorem atomTruth_separation (member : Bool) (A : ZFSet.{u}) (hA : RelationalUniverse A)
    {n : Nat} (i j : Fin n) :
    truthSet A (atomFormula member i j) = ZFSet.sep
      (fun s => (atomBody member).holds QR.zmem RelationalUniverse
        (extend s (extend (natSet i.val) (fun _ : Fin 1 => natSet j.val))))
      (assignmentSpace A n) := by
  apply supported_ext A n _ _ (truthSet_subset_space A _) ?_
  · intro a ha
    have hag : assignmentGraph a ∈ assignmentSpace A n :=
      (mem_assignmentSpace A _ n).mpr (assignmentGraph_isAssignment A a ha)
    rw [ZFSet.mem_sep, graph_mem_truthSet, atomBody_graph member A hA a ha i j]
    simp only [ha, hag, true_and]
    cases member <;> rfl
  · intro s hs
    exact (ZFSet.mem_sep.mp hs).1

theorem atomTruth_relational (member : Bool) (A : ZFSet.{u}) (hA : RelationalUniverse A)
    {n : Nat} (i j : Fin n) : RelationalUniverse (truthSet A (atomFormula member i j)) := by
  rw [atomTruth_separation member A hA i j]
  exact separation (atomBody member)
    (extend (natSet i.val) (fun _ : Fin 1 => natSet j.val))
    (tupleIn_extend_iff.mpr ⟨finite_in_relationalUniverse _ ⟨i.val, rfl⟩,
      fun _ => finite_in_relationalUniverse _ ⟨j.val, rfl⟩⟩)
    (assignmentSpace A n) (assignmentSpace_relational A hA n)

end OperationalUniverses.ConcreteZF.CodedTruthSets
