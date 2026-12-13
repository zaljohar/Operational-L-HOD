import ConcreteZF.CodedExistential

/-!
# Uniform parameter sections of set-coded truth relations

The formula has no formula-code parameter: it takes the already certified
truth set, a finite assignment graph of parameters, and its arity.  It
describes exactly the subset of the local domain defined by that parameter
section.  This is the final local step in the uniform Def graph.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.CodedParameterSections

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure QR
open RelationalReflection FiniteTrace FiniteAssignments AssignmentExtension CodedTruthSets CodedExistential

universe u

/-- Free coordinates [element, A, parameter arity, truth set, parameter graph]. -/
def sectionBody : Formula 5 :=
  .conj (.member 0 1) (.existsFirst (.existsFirst
    (.conj (unaryAt successorGraph 1 4)
      (.conj (.member 0 5)
        (.conj (assignmentAt 0 1 3) (extensionAt 6 0 2 4 3))))))

theorem sectionBody_correct (A : ZFSet.{u}) (hA : RelationalUniverse A)
    {n : Nat} (p : Formula (n + 1)) (params : Assignment ZFSet.{u} n)
    (hparams : TupleIn (fun x => x ∈ A) params) (x : ZFSet.{u}) :
    sectionBody.holds QR.zmem RelationalUniverse
      (extend x (extend A (extend (natSet n)
        (extend (truthSet A p) (fun _ : Fin 1 => assignmentGraph params))))) ↔
      x ∈ A ∧ p.holds QR.zmem (fun x => x ∈ A) (extend x params) := by
  simp only [sectionBody, Formula.holds, LocalFormula.unaryAt_holds,
    assignmentAt_holds, extensionAt_holds]
  have hn : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
  constructor
  · rintro ⟨hxA, m, hmC, t, htC, hm, htP, ht, hext⟩
    have hm' := (QR.ClassLocal.successorGraph_local
      (fun _ hy _ hz => relationalUniverse_transitive hy hz) hn hmC).mp hm
    change m = natSet (n + 1) at hm'
    subst m
    have ht' := (assignmentFormula_relational t (natSet (n + 1)) A htC hmC hA).mp ht
    obtain ⟨b, hb, rfl⟩ := (isAssignment_iff_graph A t).mp ht'
    have hb' := (extensionFormula_graph A hA params b hparams hb x hxA).mp hext
    have hp := ((graph_mem_truthSet A p b).mp htP).2
    exact ⟨hxA, hb' ▸ hp⟩
  · rintro ⟨hxA, hp⟩
    have hmC : RelationalUniverse (natSet.{u} (n + 1)) :=
      finite_in_relationalUniverse _ ⟨n + 1, rfl⟩
    have hb : TupleIn (fun y => y ∈ A) (extend x params) :=
      tupleIn_extend_iff.mpr ⟨hxA, hparams⟩
    have htC := assignmentGraph_relational (extend x params)
      (fun i => relationalUniverse_transitive hA (hb i))
    refine ⟨hxA, natSet (n + 1), hmC, assignmentGraph (extend x params), htC,
      ?_, (graph_mem_truthSet A p (extend x params)).mpr ⟨hb, hp⟩, ?_, ?_⟩
    · exact (QR.ClassLocal.successorGraph_local
        (fun _ hy _ hz => relationalUniverse_transitive hy hz) hn hmC).mpr rfl
    · exact (assignmentFormula_relational _ _ A htC hmC hA).mpr
        (assignmentGraph_isAssignment A (extend x params) hb)
    · exact (extensionFormula_graph A hA params (extend x params) hparams hb x hxA).mpr rfl

/-- Free coordinates [output subset, A, parameter arity, truth set, parameter graph]. -/
def sectionGraph : Formula 5 := comprehensionGraph sectionBody

theorem sectionGraph_relational (Y A : ZFSet.{u})
    (hY : RelationalUniverse Y) (hA : RelationalUniverse A)
    {n : Nat} (p : Formula (n + 1)) (params : Assignment ZFSet.{u} n)
    (hparams : TupleIn (fun x => x ∈ A) params) :
    sectionGraph.holds QR.zmem RelationalUniverse
      (extend Y (extend A (extend (natSet n)
        (extend (truthSet A p) (fun _ : Fin 1 => assignmentGraph params))))) ↔
      Y = ZFSet.sep (fun x => p.holds QR.zmem (fun x => x ∈ A) (extend x params)) A := by
  rw [sectionGraph, LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_sep]
    constructor
    · intro hx
      have hxC := relationalUniverse_transitive hY hx
      exact (sectionBody_correct A hA p params hparams x).mp ((h x hxC).mp hx)
    · intro hx
      have hxC := relationalUniverse_transitive hA hx.1
      exact (h x hxC).mpr ((sectionBody_correct A hA p params hparams x).mpr hx)
  · rintro rfl x hxC
    exact ZFSet.mem_sep.trans (sectionBody_correct A hA p params hparams x).symm

def sectionAt {m : Nat} (out domain arity truth params : Fin m) : Formula m :=
  rename (Fin.cases out (Fin.cases domain (Fin.cases arity
    (Fin.cases truth (fun _ => params))))) sectionGraph

theorem sectionAt_holds {V : Type u} (mem : V → V → Prop) (D : V → Prop)
    {m : Nat} (out domain arity truth params : Fin m) (a : Assignment V m) :
    (sectionAt out domain arity truth params).holds mem D a ↔
      sectionGraph.holds mem D (extend (a out) (extend (a domain)
        (extend (a arity) (extend (a truth) (fun _ : Fin 1 => a params))))) := by
  rw [sectionAt, rename_holds]
  have heq : (fun i => a (Fin.cases out (Fin.cases domain (Fin.cases arity
      (Fin.cases truth (fun _ => params)))) i)) =
      extend (a out) (extend (a domain) (extend (a arity)
        (extend (a truth) (fun _ : Fin 1 => a params)))) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))) i
  rw [heq]

end OperationalUniverses.ConcreteZF.CodedParameterSections
