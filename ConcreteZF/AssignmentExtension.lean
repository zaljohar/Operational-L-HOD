import ConcreteZF.FiniteAssignments

/-!
# A uniform formula for prepending a value to an assignment

Finite assignments are graphs on natural ordinals.  Prepending a value puts
it at zero and shifts every old coordinate to its successor.  The formulas
below express that operation using only membership and equality, including
the actual QR graph formulas already proved absolute for the class.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.AssignmentExtension

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure QR
open RelationalReflection FiniteTrace FiniteAssignments

universe u

def zeroValueFormula : Formula 2 :=
  .existsFirst (.conj (predAt emptyFormula 0) (valueAt 1 0 2))

def zeroValueAt {n : Nat} (trace value : Fin n) : Formula n :=
  rename (Fin.cases trace (fun _ => value)) zeroValueFormula

theorem zeroValueFormula_relational (T x : ZFSet.{u})
    (hT : RelationalUniverse T) (hx : RelationalUniverse x) :
    zeroValueFormula.holds QR.zmem RelationalUniverse (extend T (fun _ : Fin 1 => x)) ↔
      QR.pair ∅ x ∈ T := by
  simp only [zeroValueFormula, Formula.holds, LocalFormula.predAt_holds]
  constructor
  · rintro ⟨e, heC, he, hv⟩
    have he0 := (QR.ClassLocal.emptyFormula_local
      (fun _ hy _ hz => relationalUniverse_transitive hy hz) (fun _ => e) heC).mp he
    subst e
    exact (valueAt_relational _ _ _ _ hT heC hx).mp hv
  · intro h
    have he : RelationalUniverse (∅ : ZFSet.{u}) := finite_in_relationalUniverse _ finite_empty
    exact ⟨∅, he, (QR.ClassLocal.emptyFormula_local
      (fun _ hy _ hz => relationalUniverse_transitive hy hz) (fun _ => ∅) he).mpr rfl,
      (valueAt_relational _ _ _ _ hT he hx).mpr h⟩

theorem zeroValueAt_relational {n : Nat} (trace value : Fin n)
    (v : Assignment ZFSet.{u} n) (hT : RelationalUniverse (v trace))
    (hx : RelationalUniverse (v value)) :
    (zeroValueAt trace value).holds QR.zmem RelationalUniverse v ↔
      QR.pair ∅ (v value) ∈ v trace := by
  rw [zeroValueAt, rename_holds]
  have heq : (fun i => v (Fin.cases trace (fun _ => value) i)) =
      extend (v trace) (fun _ : Fin 1 => v value) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [heq]
  exact zeroValueFormula_relational _ _ hT hx

def successorValueFormula : Formula 3 :=
  .existsFirst (.conj (unaryAt successorGraph 0 2) (valueAt 1 0 3))

def successorValueAt {n : Nat} (trace index value : Fin n) : Formula n :=
  rename (Fin.cases trace (Fin.cases index (fun _ => value))) successorValueFormula

theorem successorValueFormula_relational (T x : ZFSet.{u}) (n : Nat)
    (hT : RelationalUniverse T) (hx : RelationalUniverse x) :
    successorValueFormula.holds QR.zmem RelationalUniverse
      (extend T (extend (natSet n) (fun _ : Fin 1 => x))) ↔
      QR.pair (natSet (n + 1)) x ∈ T := by
  simp only [successorValueFormula, Formula.holds, LocalFormula.unaryAt_holds]
  have hn : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
  constructor
  · rintro ⟨j, hjC, hj, hv⟩
    have heq := (QR.ClassLocal.successorGraph_local
      (fun _ hy _ hz => relationalUniverse_transitive hy hz) hn hjC).mp hj
    change j = natSet (n + 1) at heq
    subst j
    exact (valueAt_relational _ _ _ _ hT hjC hx).mp hv
  · intro h
    have hj : RelationalUniverse (natSet.{u} (n + 1)) :=
      finite_in_relationalUniverse _ ⟨n + 1, rfl⟩
    exact ⟨natSet (n + 1), hj, (QR.ClassLocal.successorGraph_local
      (fun _ hy _ hz => relationalUniverse_transitive hy hz) hn hj).mpr rfl,
      (valueAt_relational _ _ _ _ hT hj hx).mpr h⟩

theorem successorValueAt_relational {m : Nat} (trace index value : Fin m)
    (v : Assignment ZFSet.{u} m) (n : Nat) (hi : v index = natSet n)
    (hT : RelationalUniverse (v trace)) (hx : RelationalUniverse (v value)) :
    (successorValueAt trace index value).holds QR.zmem RelationalUniverse v ↔
      QR.pair (natSet (n + 1)) (v value) ∈ v trace := by
  rw [successorValueAt, rename_holds]
  have heq : (fun i => v (Fin.cases trace (Fin.cases index (fun _ => value)) i)) =
      extend (v trace) (extend (natSet n) (fun _ : Fin 1 => v value)) := by
    funext i
    exact Fin.cases rfl (Fin.cases hi (fun _ => rfl)) i
  rw [heq]
  exact successorValueFormula_relational _ _ n hT hx

/-- Free coordinates are [old graph, new graph, new value, old arity, A]. -/
def extensionFormula : Formula 5 :=
  .conj (zeroValueAt 1 2)
    (forallFormula (forallFormula
      (impFormula (.conj (.member 1 5) (.member 0 6))
        (iffFormula (valueAt 2 1 0) (successorValueAt 3 1 0)))))

def extensionAt {n : Nat} (old new value arity domain : Fin n) : Formula n :=
  rename (Fin.cases old (Fin.cases new (Fin.cases value
    (Fin.cases arity (fun _ => domain))))) extensionFormula

theorem extensionAt_holds {V : Type u} (mem : V → V → Prop) (D : V → Prop)
    {n : Nat} (old new value arity domain : Fin n) (a : Assignment V n) :
    (extensionAt old new value arity domain).holds mem D a ↔
      extensionFormula.holds mem D (extend (a old) (extend (a new)
        (extend (a value) (extend (a arity) (fun _ : Fin 1 => a domain))))) := by
  rw [extensionAt, rename_holds]
  have heq : (fun i => a (Fin.cases old (Fin.cases new (Fin.cases value
      (Fin.cases arity (fun _ => domain)))) i)) =
      extend (a old) (extend (a new) (extend (a value)
        (extend (a arity) (fun _ : Fin 1 => a domain)))) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))) i
  rw [heq]

theorem extensionFormula_graph (A : ZFSet.{u}) (hA : RelationalUniverse A)
    {n : Nat} (a : Assignment ZFSet.{u} n) (b : Assignment ZFSet.{u} (n + 1))
    (ha : TupleIn (fun x => x ∈ A) a) (hb : TupleIn (fun x => x ∈ A) b)
    (x : ZFSet.{u}) (hx : x ∈ A) :
    extensionFormula.holds QR.zmem RelationalUniverse
      (extend (assignmentGraph a) (extend (assignmentGraph b)
        (extend x (extend (natSet n) (fun _ : Fin 1 => A))))) ↔ b = extend x a := by
  have hag : RelationalUniverse (assignmentGraph a) :=
    assignmentGraph_relational a (fun i => relationalUniverse_transitive hA (ha i))
  have hbg : RelationalUniverse (assignmentGraph b) :=
    assignmentGraph_relational b (fun i => relationalUniverse_transitive hA (hb i))
  have hxC := relationalUniverse_transitive hA hx
  simp only [extensionFormula, Formula.holds, LocalFormula.forall_holds,
    LocalFormula.imp_holds, LocalFormula.iff_holds]
  rw [zeroValueAt_relational _ _ _ hbg hxC]
  have hz : QR.pair ∅ x ∈ assignmentGraph b ↔ x = b 0 :=
    pair_mem_assignmentGraph b 0 x
  change (QR.pair ∅ x ∈ assignmentGraph b ∧ _) ↔ _
  rw [hz]
  constructor
  · rintro ⟨hzero, htail⟩
    funext i
    refine Fin.cases hzero.symm (fun j => ?_) i
    have hj : natSet j.val ∈ natSet.{u} n := (natSet_mem_natSet j.val n).mpr j.isLt
    have hjC : RelationalUniverse (natSet.{u} j.val) :=
      finite_in_relationalUniverse _ ⟨j.val, rfl⟩
    have hyC := relationalUniverse_transitive hA (ha j)
    have ht := htail (natSet j.val) hjC (a j) hyC ⟨hj, ha j⟩
    let v : Assignment ZFSet.{u} 7 := extend (a j) (extend (natSet j.val)
      (extend (assignmentGraph a) (extend (assignmentGraph b)
        (extend x (extend (natSet n) (fun _ : Fin 1 => A))))))
    have hl := (valueAt_relational 2 1 0 v hag hjC hyC).mpr
      ((pair_mem_assignmentGraph a j (a j)).mpr rfl)
    have hr := ht.mp hl
    have hr' := (successorValueAt_relational 3 1 0 v j.val rfl hbg hyC).mp hr
    exact ((pair_mem_assignmentGraph b j.succ (a j)).mp hr').symm
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro i hiC y hyC ⟨hin, hyA⟩
    obtain ⟨j, rfl⟩ := (mem_natSet_iff i n).mp hin
    rw [valueAt_relational _ _ _ _ hag hiC hyC,
      successorValueAt_relational _ _ _ _ j.val rfl hbg hyC]
    change QR.pair (natSet j.val) y ∈ assignmentGraph a ↔
      QR.pair (natSet (j.val + 1)) y ∈ assignmentGraph (extend x a)
    rw [pair_mem_assignmentGraph a j y]
    simpa only [Fin.val_succ, extend_succ] using
      (pair_mem_assignmentGraph (extend x a) j.succ y).symm

end OperationalUniverses.ConcreteZF.AssignmentExtension
