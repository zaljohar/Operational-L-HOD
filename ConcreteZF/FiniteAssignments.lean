import ConcreteZF.FiniteTrace
import ConcreteZF.RelationalReplacement

/-!
# Set-coded finite assignments

An assignment is coded by its finite QR graph with von Neumann natural-number
indices.  A single first-order formula recognizes these graphs.  The whole
space of assignments to a finite number of variables belongs to the actual
relational universe whenever the domain does; this uses the already proved
internal power-set and Separation theorems, with no fullness assumption.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.FiniteAssignments

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure QR
open RelationalReflection FiniteTrace

universe u

def assignmentGraph {n : Nat} (a : Assignment ZFSet.{u} n) : ZFSet.{u} :=
  ZFSet.range (fun i : Fin n => QR.pair (natSet i.val) (a i))

theorem mem_assignmentGraph {n : Nat} (a : Assignment ZFSet.{u} n) (z : ZFSet.{u}) :
    z ∈ assignmentGraph a ↔ ∃ i : Fin n, z = QR.pair (natSet i.val) (a i) := by
  rw [assignmentGraph, ZFSet.mem_range]
  exact exists_congr (fun _ => eq_comm)

theorem pair_mem_assignmentGraph {n : Nat} (a : Assignment ZFSet.{u} n)
    (i : Fin n) (x : ZFSet.{u}) :
    QR.pair (natSet i.val) x ∈ assignmentGraph a ↔ x = a i := by
  rw [mem_assignmentGraph]
  constructor
  · rintro ⟨j, hj⟩
    have hp := QR.pair_injective hj
    have hij : i = j := Fin.ext (natSet_injective hp.1)
    simpa only [hij] using hp.2
  · rintro rfl
    exact ⟨i, rfl⟩

theorem assignmentGraph_injective {n : Nat} :
    Function.Injective (@assignmentGraph.{u} n) := by
  intro a b h
  funext i
  have hm := (pair_mem_assignmentGraph a i (a i)).mpr rfl
  rw [h] at hm
  exact (pair_mem_assignmentGraph b i (a i)).mp hm

def IsAssignment (A k s : ZFSet.{u}) : Prop :=
  (∀ z, z ∈ s → ∃ i, i ∈ k ∧ ∃ x, x ∈ A ∧ z = QR.pair i x) ∧
  (∀ i, i ∈ k → ∃ x, x ∈ A ∧ QR.pair i x ∈ s) ∧
  (∀ i, i ∈ k → ∀ x, x ∈ A → ∀ y, y ∈ A →
    QR.pair i x ∈ s → QR.pair i y ∈ s → x = y)

theorem assignmentGraph_isAssignment {n : Nat} (A : ZFSet.{u})
    (a : Assignment ZFSet.{u} n) (ha : ∀ i, a i ∈ A) :
    IsAssignment A (natSet n) (assignmentGraph a) := by
  constructor
  · intro z hz
    obtain ⟨i, rfl⟩ := (mem_assignmentGraph a z).mp hz
    exact ⟨natSet i.val, (natSet_mem_natSet i.val n).mpr i.isLt, a i, ha i, rfl⟩
  constructor
  · intro i hi
    obtain ⟨j, rfl⟩ := (mem_natSet_iff i n).mp hi
    exact ⟨a j, ha j, (pair_mem_assignmentGraph a j (a j)).mpr rfl⟩
  · intro i hi x _ y _ hx hy
    obtain ⟨j, rfl⟩ := (mem_natSet_iff i n).mp hi
    exact ((pair_mem_assignmentGraph a j x).mp hx).trans
      ((pair_mem_assignmentGraph a j y).mp hy).symm

theorem isAssignment_iff_graph {n : Nat} (A s : ZFSet.{u}) :
    IsAssignment A (natSet n) s ↔
      ∃ a : Assignment ZFSet.{u} n, (∀ i, a i ∈ A) ∧ s = assignmentGraph a := by
  constructor
  · rintro ⟨hsupport, htotal, hunique⟩
    choose a ha hag using fun i : Fin n =>
      htotal (natSet i.val) ((natSet_mem_natSet i.val n).mpr i.isLt)
    refine ⟨a, ha, ?_⟩
    apply ZFSet.ext
    intro z
    rw [mem_assignmentGraph]
    constructor
    · intro hz
      obtain ⟨i, hi, x, hx, rfl⟩ := hsupport z hz
      obtain ⟨j, rfl⟩ := (mem_natSet_iff i n).mp hi
      have heq : x = a j := hunique (natSet j.val)
        ((natSet_mem_natSet j.val n).mpr j.isLt) x hx (a j) (ha j) hz (hag j)
      exact ⟨j, heq ▸ rfl⟩
    · rintro ⟨i, rfl⟩
      exact hag i
  · rintro ⟨a, ha, rfl⟩
    exact assignmentGraph_isAssignment A a ha

def assignmentSpace (A : ZFSet.{u}) (n : Nat) : ZFSet.{u} :=
  ZFSet.range (fun a : Fin n → Shrink.{u} A =>
    assignmentGraph (fun i => ((equivShrink A).symm (a i)).val))

theorem mem_assignmentSpace (A s : ZFSet.{u}) (n : Nat) :
    s ∈ assignmentSpace A n ↔ IsAssignment A (natSet n) s := by
  rw [assignmentSpace, ZFSet.mem_range, isAssignment_iff_graph]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun i => ((equivShrink A).symm (a i)).val,
      fun i => ((equivShrink A).symm (a i)).property, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => equivShrink A ⟨a i, ha i⟩, ?_⟩
    have heq : (fun i : Fin n => ((equivShrink A).symm
        (equivShrink A ⟨a i, ha i⟩)).val) = a := by
      funext i
      simp only [Equiv.symm_apply_apply]
    exact congrArg assignmentGraph heq

def supportFormula : Formula 3 :=
  forallFormula (impFormula (.member 0 1)
    (.existsFirst (.existsFirst
      (.conj (.member 1 4) (.conj (.member 0 5) (pairAt pairGraph 2 1 0))))))

def totalFormula : Formula 3 :=
  forallFormula (impFormula (.member 0 2)
    (.existsFirst (.conj (.member 0 4) (valueAt 2 1 0))))

def uniqueFormula : Formula 3 :=
  forallFormula (forallFormula (forallFormula
    (impFormula (.conj (.member 2 4) (.conj (.member 1 5) (.conj (.member 0 5)
      (.conj (valueAt 3 2 1) (valueAt 3 2 0))))) (.equal 1 0))))

/-- Free coordinates are the graph, its finite ordinal domain, and the
common set of allowed values. -/
def assignmentFormula : Formula 3 :=
  .conj supportFormula (.conj totalFormula uniqueFormula)

def assignmentAt {n : Nat} (graph arity domain : Fin n) : Formula n :=
  rename (Fin.cases graph (Fin.cases arity (fun _ => domain))) assignmentFormula

theorem assignmentAt_holds {V : Type u} (mem : V → V → Prop) (D : V → Prop)
    {n : Nat} (graph arity domain : Fin n) (a : Assignment V n) :
    (assignmentAt graph arity domain).holds mem D a ↔
      assignmentFormula.holds mem D
        (extend (a graph) (extend (a arity) (fun _ : Fin 1 => a domain))) := by
  rw [assignmentAt, rename_holds]
  have heq : (fun i => a (Fin.cases graph (Fin.cases arity (fun _ => domain)) i)) =
      extend (a graph) (extend (a arity) (fun _ : Fin 1 => a domain)) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  rw [heq]

theorem pairAt_relational {n : Nat} (out left right : Fin n)
    (a : Assignment ZFSet.{u} n) (ho : RelationalUniverse (a out))
    (hl : RelationalUniverse (a left)) (hr : RelationalUniverse (a right)) :
    (pairAt pairGraph out left right).holds QR.zmem RelationalUniverse a ↔
      a out = QR.pair (a left) (a right) := by
  rw [pairAt, rename_holds]
  have heq : (fun i => a (Fin.cases out (Fin.cases left (fun _ => right)) i)) =
      extend (a out) (extend (a left) (fun _ : Fin 1 => a right)) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  rw [heq]
  exact QR.ClassLocal.pairGraph_relational hl hr ho

theorem supportFormula_relational (s k A : ZFSet.{u})
    (hs : RelationalUniverse s) (hk : RelationalUniverse k) (hA : RelationalUniverse A) :
    supportFormula.holds QR.zmem RelationalUniverse (extend s (extend k (fun _ => A))) ↔
      ∀ z, z ∈ s → ∃ i, i ∈ k ∧ ∃ x, x ∈ A ∧ z = QR.pair i x := by
  simp only [supportFormula, LocalFormula.forall_holds, LocalFormula.imp_holds, Formula.holds]
  constructor
  · intro h z hz
    have hzC := relationalUniverse_transitive hs hz
    obtain ⟨i, hiC, x, hxC, hik, hxA, hp⟩ := h z hzC hz
    exact ⟨i, hik, x, hxA, (pairAt_relational _ _ _ _ hzC hiC hxC).mp hp⟩
  · intro h z hzC hz
    obtain ⟨i, hik, x, hxA, hp⟩ := h z hz
    have hiC := relationalUniverse_transitive hk hik
    have hxC := relationalUniverse_transitive hA hxA
    exact ⟨i, hiC, x, hxC, hik, hxA, (pairAt_relational _ _ _ _ hzC hiC hxC).mpr hp⟩

theorem totalFormula_relational (s k A : ZFSet.{u})
    (hs : RelationalUniverse s) (hk : RelationalUniverse k) (hA : RelationalUniverse A) :
    totalFormula.holds QR.zmem RelationalUniverse (extend s (extend k (fun _ => A))) ↔
      ∀ i, i ∈ k → ∃ x, x ∈ A ∧ QR.pair i x ∈ s := by
  simp only [totalFormula, LocalFormula.forall_holds, LocalFormula.imp_holds, Formula.holds]
  constructor
  · intro h i hi
    have hiC := relationalUniverse_transitive hk hi
    obtain ⟨x, hxC, hxA, hp⟩ := h i hiC hi
    exact ⟨x, hxA, (valueAt_relational _ _ _ _ hs hiC hxC).mp hp⟩
  · intro h i hiC hi
    obtain ⟨x, hxA, hp⟩ := h i hi
    have hxC := relationalUniverse_transitive hA hxA
    exact ⟨x, hxC, hxA, (valueAt_relational _ _ _ _ hs hiC hxC).mpr hp⟩

theorem uniqueFormula_relational (s k A : ZFSet.{u})
    (hs : RelationalUniverse s) (hk : RelationalUniverse k) (hA : RelationalUniverse A) :
    uniqueFormula.holds QR.zmem RelationalUniverse (extend s (extend k (fun _ => A))) ↔
      ∀ i, i ∈ k → ∀ x, x ∈ A → ∀ y, y ∈ A →
        QR.pair i x ∈ s → QR.pair i y ∈ s → x = y := by
  simp only [uniqueFormula, LocalFormula.forall_holds, LocalFormula.imp_holds, Formula.holds]
  constructor
  · intro h i hi x hx y hy hix hiy
    have hiC := relationalUniverse_transitive hk hi
    have hxC := relationalUniverse_transitive hA hx
    have hyC := relationalUniverse_transitive hA hy
    exact h i hiC x hxC y hyC ⟨hi, hx, hy,
      (valueAt_relational _ _ _ _ hs hiC hxC).mpr hix,
      (valueAt_relational _ _ _ _ hs hiC hyC).mpr hiy⟩
  · intro h i hiC x hxC y hyC ⟨hi, hx, hy, hix, hiy⟩
    exact h i hi x hx y hy
      ((valueAt_relational _ _ _ _ hs hiC hxC).mp hix)
      ((valueAt_relational _ _ _ _ hs hiC hyC).mp hiy)

theorem assignmentFormula_relational (s k A : ZFSet.{u})
    (hs : RelationalUniverse s) (hk : RelationalUniverse k) (hA : RelationalUniverse A) :
    assignmentFormula.holds QR.zmem RelationalUniverse (extend s (extend k (fun _ => A))) ↔
      IsAssignment A k s := by
  simp only [assignmentFormula, Formula.holds, IsAssignment,
    supportFormula_relational s k A hs hk hA,
    totalFormula_relational s k A hs hk hA,
    uniqueFormula_relational s k A hs hk hA]

theorem assignmentGraph_relational {n : Nat} (a : Assignment ZFSet.{u} n)
    (ha : TupleIn RelationalUniverse a) : RelationalUniverse (assignmentGraph a) := by
  apply finiteRange_relational
  intro i
  exact global_point_pair qrHierarchy (hierarchy_directed qrOps rfl)
    (finite_in_relationalUniverse _ ⟨i.val, rfl⟩) (ha i)

theorem assignmentGraph_subset_product {n : Nat} (A : ZFSet.{u})
    (a : Assignment ZFSet.{u} n) (ha : ∀ i, a i ∈ A) :
    assignmentGraph a ⊆ qrOps.product (natSet n) A := by
  intro z hz
  obtain ⟨i, rfl⟩ := (mem_assignmentGraph a z).mp hz
  apply (qrPairCoding.mem_product _ _ _).mpr
  exact ⟨natSet i.val, a i, (natSet_mem_natSet i.val n).mpr i.isLt, ha i, rfl⟩

/-- The actual full assignment space over a finite ordinal is in the
relational universe.  Its fullness follows from finite graph closure. -/
theorem assignmentSpace_relational (A : ZFSet.{u}) (hA : RelationalUniverse A) (n : Nat) :
    RelationalUniverse (assignmentSpace A n) := by
  have hn : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
  let P := qrOps.product (natSet n) A
  have hP : RelationalUniverse P :=
    global_product qrHierarchy (hierarchy_directed qrOps rfl) hn hA
  let Q := ZFSet.sep RelationalUniverse (ZFSet.powerset P)
  have hQ : RelationalUniverse Q := relative_powerset P hP
  have hsep := separation assignmentFormula (extend (natSet n) (fun _ : Fin 1 => A))
    (tupleIn_extend_iff.mpr ⟨hn, fun _ => hA⟩) Q hQ
  have heq : ZFSet.sep
      (fun s => assignmentFormula.holds QR.zmem RelationalUniverse
        (extend s (extend (natSet n) (fun _ : Fin 1 => A)))) Q = assignmentSpace A n := by
    apply ZFSet.ext
    intro s
    rw [ZFSet.mem_sep, mem_assignmentSpace]
    constructor
    · rintro ⟨hsQ, hs⟩
      exact (assignmentFormula_relational s _ A (relationalUniverse_transitive hQ hsQ) hn hA).mp hs
    · intro hs
      obtain ⟨a, ha, rfl⟩ := (isAssignment_iff_graph A s).mp hs
      have hag : RelationalUniverse (assignmentGraph a) :=
        assignmentGraph_relational a (fun i => relationalUniverse_transitive hA (ha i))
      refine ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr
        (assignmentGraph_subset_product A a ha), hag⟩, ?_⟩
      exact (assignmentFormula_relational _ _ A hag hn hA).mpr (assignmentGraph_isAssignment A a ha)
  exact heq ▸ hsep

/-- Uniform graph of the finite assignment-space operation. -/
def assignmentSpaceGraph : Formula 3 := comprehensionGraph assignmentFormula

theorem assignmentSpaceGraph_relational (S A : ZFSet.{u})
    (hS : RelationalUniverse S) (hA : RelationalUniverse A) (n : Nat) :
    assignmentSpaceGraph.holds QR.zmem RelationalUniverse
      (extend S (extend (natSet n) (fun _ : Fin 1 => A))) ↔ S = assignmentSpace A n := by
  rw [assignmentSpaceGraph, LocalFormula.comprehension_holds]
  have hn : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
  have hspace := assignmentSpace_relational A hA n
  constructor
  · intro h
    apply ZFSet.ext
    intro s
    constructor
    · intro hs
      have hsC := relationalUniverse_transitive hS hs
      exact (mem_assignmentSpace A s n).mpr
        ((assignmentFormula_relational s _ A hsC hn hA).mp ((h s hsC).mp hs))
    · intro hs
      have hsC := relationalUniverse_transitive hspace hs
      exact (h s hsC).mpr ((assignmentFormula_relational s _ A hsC hn hA).mpr
        ((mem_assignmentSpace A s n).mp hs))
  · rintro rfl s hsC
    exact (mem_assignmentSpace A s n).trans
      (assignmentFormula_relational s _ A hsC hn hA).symm

end OperationalUniverses.ConcreteZF.FiniteAssignments
