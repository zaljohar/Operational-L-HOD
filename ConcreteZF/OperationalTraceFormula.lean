import Mathlib.Tactic.FinCases
import ConcreteZF.OperationalTraces

/-!
# A single finite formula for finitary operational generation

The formula quantifies an actual natural-indexed trace. Every entry is a
seed or is justified by one of finitely many supplied first-order rule
graphs using earlier entries. The construction below binds the finitely
many inputs of each rule and forms a finite disjunction of rule branches.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.FiniteTrace

open FormulaCompiler DefinableClosure SetOperationDefinability

universe u v

def anyOf {k n : Nat} (ps : Fin n → Formula k) : Formula k :=
  .neg (allOf (fun i => .neg (ps i)))

theorem anyOf_holds {U : Type u} (mem : U → U → Prop) (C : U → Prop)
    {k n : Nat} (ps : Fin n → Formula k) (a : Assignment U k) :
    (anyOf ps).holds mem C a ↔ ∃ i, (ps i).holds mem C a := by
  classical
  simp only [anyOf, Formula.holds, allOf_holds, not_forall, not_not]

def graphAssignment {n : Nat} (a : Fin n → ZFSet.{u}) (x X : ZFSet.{u}) :
    Assignment ZFSet.{u} (n + 2) := Fin.lastCases X (extend x a)

def argumentIndex (n : Nat) (i : Fin n) : Fin (4 + (n + n)) :=
  frontIndex (n + n) (Fin.castAdd n i)

def predecessorIndex (n : Nat) (i : Fin n) : Fin (4 + (n + n)) :=
  frontIndex (n + n) (Fin.natAdd n i)

def ruleGraphRename (n : Nat) : Fin (n + 2) → Fin (4 + (n + n)) :=
  Fin.lastCases (backIndex (n + n) 3)
    (Fin.cases (backIndex (n + n) 2) (argumentIndex n))

/-- Free variables are `[trace, current-index, output, base-parameter]`. -/
def branchFormula (n : Nat) (graph : Formula (n + 2)) : Formula 4 :=
  existsMany (n + n) (.conj
    (allOf (fun i : Fin n => .conj
      (.member (predecessorIndex n i) (backIndex (n + n) 1))
      (valueAt (backIndex (n + n) 0) (predecessorIndex n i) (argumentIndex n i))))
    (rename (ruleGraphRename n) graph))

theorem ruleGraphRename_assignment {n : Nat} (q : Assignment ZFSet.{u} (n + n))
    (a : Assignment ZFSet.{u} 4) :
    (fun i => prepend q a (ruleGraphRename n i)) =
      graphAssignment (fun i => q (Fin.castAdd n i)) (a 2) (a 3) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [ruleGraphRename, Fin.lastCases_last, prepend_back, graphAssignment]
  · simp only [ruleGraphRename, Fin.lastCases_castSucc, graphAssignment]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cases_zero, prepend_back, extend_zero]
    · simp only [Fin.cases_succ, argumentIndex, prepend_front, extend_succ]

theorem branchFormula_holds {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C) (hω : C ZFSet.omega)
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    {n : Nat} (graph : Formula (n + 2)) (v : Assignment ZFSet.{u} 4)
    (hT : C (v 0)) :
    (branchFormula n graph).holds QR.zmem C v ↔
      ∃ (a indices : Fin n → ZFSet.{u}),
        (∀ i, C (a i)) ∧ (∀ i, C (indices i)) ∧
        (∀ i, indices i ∈ v 1 ∧ QR.pair (indices i) (a i) ∈ v 0) ∧
        graph.holds QR.zmem C (graphAssignment a (v 2) (v 3)) := by
  rw [branchFormula, existsMany_holds]
  constructor
  · rintro ⟨q, hqC, hprev, hgraph⟩
    have hprev' := (allOf_holds QR.zmem C _ _).mp hprev
    refine ⟨(fun i => q (Fin.castAdd n i)), (fun i => q (Fin.natAdd n i)),
      (fun i => hqC (Fin.castAdd n i)), (fun i => hqC (Fin.natAdd n i)), ?_, ?_⟩
    · intro i
      obtain ⟨hi, hv⟩ := hprev' i
      have hval := (valueAt_class htrans hω hpair
        (backIndex (n + n) 0) (predecessorIndex n i) (argumentIndex n i)
        (prepend q v) (by simpa only [prepend_back] using hT)
        (by simpa only [predecessorIndex, prepend_front] using hqC (Fin.natAdd n i))
        (by simpa only [argumentIndex, prepend_front] using hqC (Fin.castAdd n i))).mp hv
      exact ⟨by simpa only [Formula.holds, predecessorIndex, prepend_front, prepend_back] using hi,
        by simpa only [predecessorIndex, argumentIndex, prepend_front, prepend_back] using hval⟩
    · rw [rename_holds, ruleGraphRename_assignment] at hgraph
      exact hgraph
  · rintro ⟨a, indices, haC, hiC, hprev, hgraph⟩
    let q : Assignment ZFSet.{u} (n + n) := appendAssignment a indices
    have hqC : ∀ i, C (q i) := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [q, appendAssignment, Fin.addCases_left] using haC j
      · simpa only [q, appendAssignment, Fin.addCases_right] using hiC j
    refine ⟨q, hqC, ?_, ?_⟩
    · apply (allOf_holds QR.zmem C _ _).mpr
      intro i
      refine ⟨?_, ?_⟩
      · simpa only [Formula.holds, predecessorIndex, prepend_front, prepend_back,
          q, appendAssignment, Fin.addCases_right] using (hprev i).1
      · apply (valueAt_class htrans hω hpair
          (backIndex (n + n) 0) (predecessorIndex n i) (argumentIndex n i)
          (prepend q v) (by simpa only [prepend_back] using hT)
          (by simpa only [predecessorIndex, prepend_front, q, appendAssignment,
            Fin.addCases_right] using hiC i)
          (by simpa only [argumentIndex, prepend_front, q, appendAssignment,
            Fin.addCases_left] using haC i)).mpr
        simpa only [predecessorIndex, argumentIndex, prepend_front, prepend_back,
          q, appendAssignment, Fin.addCases_left, Fin.addCases_right] using (hprev i).2
    · rw [rename_holds, ruleGraphRename_assignment]
      simpa only [q, appendAssignment, Fin.addCases_left] using hgraph

def stepFormula (rules : RuleSystem.{u+1,v} ZFSet.{u}) {m : Nat}
    (symbols : Fin m → rules.Symbol) (seedFormula : Formula 2)
    (graphs : (s : rules.Symbol) → Formula (rules.arity s + 2)) : Formula 4 :=
  QR.orFormula (QR.unaryAt seedFormula 2 3)
    (anyOf (fun i => branchFormula (rules.arity (symbols i)) (graphs (symbols i))))

theorem stepFormula_holds {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C) (hω : C ZFSet.omega)
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    (hsnd : ∀ t, C t → C (QR.snd t))
    (rules : RuleSystem.{u+1,v} ZFSet.{u}) (seed : ZFSet.{u} → Prop)
    {m : Nat} (symbols : Fin m → rules.Symbol) (hsurj : Function.Surjective symbols)
    (seedFormula : Formula 2)
    (graphs : (s : rules.Symbol) → Formula (rules.arity s + 2))
    (X : ZFSet.{u})
    (hseed : ∀ x, C x →
      (seedFormula.holds QR.zmem C (extend x (fun _ : Fin 1 => X)) ↔ seed x))
    (hgraphs : ∀ s a x, (∀ i, C (a i)) → C x →
      ((graphs s).holds QR.zmem C (graphAssignment a x X) ↔ rules.rule s a x))
    (T : ZFSet.{u}) (n : Nat) (x : ZFSet.{u}) (hT : C T) (hx : C x) :
    (stepFormula rules symbols seedFormula graphs).holds QR.zmem C
      (extend T (extend (QR.natSet n) (extend x (fun _ : Fin 1 => X)))) ↔
      traceStep rules seed T n x := by
  rw [stepFormula, LocalFormula.or_holds, LocalFormula.unaryAt_holds, anyOf_holds]
  change (seedFormula.holds QR.zmem C (extend x (fun _ : Fin 1 => X)) ∨
    ∃ i, (branchFormula (rules.arity (symbols i)) (graphs (symbols i))).holds QR.zmem C
      (extend T (extend (QR.natSet n) (extend x (fun _ : Fin 1 => X))))) ↔ _
  rw [hseed x hx]
  constructor
  · rintro (hs | ⟨i, hi⟩)
    · exact Or.inl hs
    · obtain ⟨a, indices, haC, _, hprev, hg⟩ :=
        (branchFormula_holds htrans hω hpair (graphs (symbols i)) _ hT).mp hi
      have hindices : ∀ j, ∃ k : Fin n, indices j = QR.natSet k.val :=
        fun j => (mem_natSet_iff (indices j) n).mp (hprev j).1
      choose ks hks using hindices
      refine Or.inr ⟨symbols i, a, (fun j => (ks j).val), ?_, ?_⟩
      · intro j
        exact ⟨(ks j).isLt, hks j ▸ (hprev j).2⟩
      · exact (hgraphs (symbols i) a x haC hx).mp hg
  · rintro (hs | ⟨s, a, indices, hprev, hr⟩)
    · exact Or.inl hs
    · obtain ⟨i, rfl⟩ := hsurj s
      have haC : ∀ j, C (a j) := by
        intro j
        have h := hsnd _ (htrans hT (hprev j).2)
        simpa only [QR.snd_pair] using h
      have hiC : ∀ j, C (QR.natSet (indices j)) :=
        fun j => htrans hω (QR.natSet_mem_omega (indices j))
      refine Or.inr ⟨i, (branchFormula_holds htrans hω hpair (graphs (symbols i)) _ hT).mpr ?_⟩
      exact ⟨a, (fun j => QR.natSet (indices j)), haC, hiC,
        (fun j => ⟨(natSet_mem_natSet (indices j) n).mpr (hprev j).1, (hprev j).2⟩),
        (hgraphs (symbols i) a x haC hx).mpr hr⟩

def swapTraceOutput : Fin 4 → Fin 4 :=
  Fin.cases 2 (Fin.cases 1 (Fin.cases 0 (fun _ => 3)))

theorem swapTraceOutput_assignment (T i x X : ZFSet.{u}) :
    (fun j => extend x (extend i (extend T (fun _ : Fin 1 => X))) (swapTraceOutput j)) =
      extend T (extend i (extend x (fun _ : Fin 1 => X))) := by
  funext j
  fin_cases j <;> rfl

/-- Free variables are `[trace, base-parameter]`. -/
def validFormula (step : Formula 4) : Formula 2 :=
  forallFormula (forallFormula (QR.impFormula
    (.conj (QR.predAt QR.finiteFormula 1) (valueAt 2 1 0))
    (rename swapTraceOutput step)))

theorem validFormula_holds {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C) (hω : C ZFSet.omega)
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    (hsnd : ∀ t, C t → C (QR.snd t))
    (rules : RuleSystem.{u+1,v} ZFSet.{u}) (seed : ZFSet.{u} → Prop)
    (step : Formula 4) (T X : ZFSet.{u}) (hT : C T)
    (hstep : ∀ n x, C x →
      (step.holds QR.zmem C
        (extend T (extend (QR.natSet n) (extend x (fun _ : Fin 1 => X)))) ↔
        traceStep rules seed T n x)) :
    (validFormula step).holds QR.zmem C (extend T (fun _ : Fin 1 => X)) ↔
      Valid rules seed T := by
  simp only [validFormula, LocalFormula.forall_holds, LocalFormula.imp_holds,
    Formula.holds, LocalFormula.predAt_holds, rename_holds, swapTraceOutput_assignment]
  change (∀ i, C i → ∀ x, C x →
    (QR.finiteFormula.holds QR.zmem C (fun _ => i) ∧
      (valueAt 2 1 0).holds QR.zmem C
        (extend x (extend i (extend T (fun _ : Fin 1 => X))))) →
    step.holds QR.zmem C (extend T (extend i (extend x (fun _ : Fin 1 => X))))) ↔ _
  constructor
  · intro h n x hentry
    have hnC := htrans hω (QR.natSet_mem_omega n)
    have hxC : C x := by simpa only [QR.snd_pair] using hsnd _ (htrans hT hentry)
    apply (hstep n x hxC).mp
    apply h (QR.natSet n) hnC x hxC
    exact ⟨(QR.ClassLocal.finiteFormula_local (fun _ hx _ hz => htrans hx hz) hω _).mpr ⟨n, rfl⟩,
      (valueAt_class htrans hω hpair 2 1 0 _ hT hnC hxC).mpr hentry⟩
  · intro h i hiC x hxC ⟨hfinite, hentry⟩
    obtain ⟨n, rfl⟩ :=
      (QR.ClassLocal.finiteFormula_local (fun _ hx _ hz => htrans hx hz) hω _).mp hfinite
    apply (hstep n x hxC).mpr
    exact h n x ((valueAt_class htrans hω hpair 2 1 0 _ hT hiC hxC).mp hentry)

/-- Free variables are `[candidate, base-parameter]`. -/
def generationFormula (step : Formula 4) : Formula 2 :=
  .existsFirst (.existsFirst (.conj (QR.predAt QR.finiteFormula 0)
    (.conj (valueAt 1 0 2) (QR.unaryAt (validFormula step) 1 3))))

theorem generationFormula_holds {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C) (hω : C ZFSet.omega)
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    (hsnd : ∀ t, C t → C (QR.snd t))
    (rules : RuleSystem.{u+1,v} ZFSet.{u}) (seed : ZFSet.{u} → Prop)
    (step : Formula 4) (x X : ZFSet.{u}) (hx : C x)
    (hstep : ∀ T, C T → ∀ n y, C y →
      (step.holds QR.zmem C
        (extend T (extend (QR.natSet n) (extend y (fun _ : Fin 1 => X)))) ↔
        traceStep rules seed T n y)) :
    (generationFormula step).holds QR.zmem C (extend x (fun _ : Fin 1 => X)) ↔
      HasTrace C rules seed x := by
  simp only [generationFormula, Formula.holds, LocalFormula.predAt_holds,
    LocalFormula.unaryAt_holds]
  change (∃ T, C T ∧ ∃ i, C i ∧
    (QR.finiteFormula.holds QR.zmem C (fun _ => i) ∧
      (valueAt 1 0 2).holds QR.zmem C
        (extend i (extend T (extend x (fun _ : Fin 1 => X)))) ∧
      (validFormula step).holds QR.zmem C (extend T (fun _ : Fin 1 => X)))) ↔ _
  constructor
  · rintro ⟨T, hT, i, hiC, hfinite, hentry, hvalid⟩
    obtain ⟨n, rfl⟩ :=
      (QR.ClassLocal.finiteFormula_local (fun _ hx _ hz => htrans hx hz) hω _).mp hfinite
    exact ⟨T, n, hT,
      (validFormula_holds htrans hω hpair hsnd rules seed step T X hT (hstep T hT)).mp hvalid,
      (valueAt_class htrans hω hpair 1 0 2 _ hT hiC hx).mp hentry⟩
  · rintro ⟨T, n, hT, hvalid, hentry⟩
    have hnC := htrans hω (QR.natSet_mem_omega n)
    exact ⟨T, hT, QR.natSet n, hnC,
      (QR.ClassLocal.finiteFormula_local (fun _ hx _ hz => htrans hx hz) hω _).mpr ⟨n, rfl⟩,
      (valueAt_class htrans hω hpair 1 0 2 _ hT hnC hx).mpr hentry,
      (validFormula_holds htrans hω hpair hsnd rules seed step T X hT (hstep T hT)).mpr hvalid⟩

def derivationFormula (rules : RuleSystem.{u+1,v} ZFSet.{u}) {m : Nat}
    (symbols : Fin m → rules.Symbol) (seedFormula : Formula 2)
    (graphs : (s : rules.Symbol) → Formula (rules.arity s + 2)) : Formula 2 :=
  generationFormula (stepFormula rules symbols seedFormula graphs)

/-- One finite first-order formula defines the least closure under all the
given guarded finitary rules. The only semantic premises are correctness of
the displayed seed/rule formulas and elementary closure of the domain class.
The trace encoding and its soundness/completeness are constructed above. -/
theorem derivationFormula_correct {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C) (hω : C ZFSet.omega)
    (hempty : C ∅) (hinsert : ∀ x A, C x → C A → C (insert x A))
    (hunion : ∀ A, C A → C (ZFSet.sUnion A : ZFSet))
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    (hsnd : ∀ t, C t → C (QR.snd t))
    (rules : RuleSystem.{u+1,v} ZFSet.{u}) (seed : ZFSet.{u} → Prop)
    {m : Nat} (symbols : Fin m → rules.Symbol) (hsurj : Function.Surjective symbols)
    (seedFormula : Formula 2)
    (graphs : (s : rules.Symbol) → Formula (rules.arity s + 2))
    (X : ZFSet.{u})
    (hseed : ∀ x, C x →
      (seedFormula.holds QR.zmem C (extend x (fun _ : Fin 1 => X)) ↔ seed x))
    (hgraphs : ∀ s a x, (∀ i, C (a i)) → C x →
      ((graphs s).holds QR.zmem C (graphAssignment a x X) ↔ rules.rule s a x))
    (hseedC : ∀ x, seed x → C x)
    (hclosed : ∀ s a x, (∀ i, C (a i)) → rules.rule s a x → C x)
    (x : ZFSet.{u}) (hx : C x) :
    (derivationFormula rules symbols seedFormula graphs).holds QR.zmem C
      (extend x (fun _ : Fin 1 => X)) ↔ Derivable rules seed x := by
  unfold derivationFormula
  refine (generationFormula_holds htrans hω hpair hsnd rules seed _ x X hx ?_).trans ?_
  · intro T hT n y hy
    exact stepFormula_holds htrans hω hpair hsnd rules seed symbols hsurj seedFormula graphs
      X hseed hgraphs T n y hT hy
  · exact (derivable_iff_hasTrace hempty hinsert hunion
      (fun n => htrans hω (QR.natSet_mem_omega n)) hpair hseedC hclosed x).symm

/-- A membership formula for the derivation closure gives an absolute
graph for its full set-valued hull, before membership of that hull in the
domain class has been proved. This is what permits separation to collect it. -/
theorem comprehensionGraph_closure {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C)
    (p : Formula 2) (X Y Z : ZFSet.{u}) (hZ : C Z)
    (hYC : ∀ x, x ∈ Y → C x)
    (hspec : ∀ x, C x →
      (p.holds QR.zmem C (extend x (fun _ : Fin 1 => X)) ↔ x ∈ Y)) :
    (comprehensionGraph p).holds QR.zmem C (extend Z (fun _ : Fin 1 => X)) ↔ Z = Y := by
  rw [LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      have hxC := htrans hZ hx
      exact (hspec x hxC).mp ((h x hxC).mp hx)
    · intro hx
      have hxC := hYC x hx
      exact (h x hxC).mpr ((hspec x hxC).mpr hx)
  · rintro rfl x hx
    exact (hspec x hx).symm

end OperationalUniverses.ConcreteZF.FiniteTrace
