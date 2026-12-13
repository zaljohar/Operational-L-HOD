import OperationalUniverses.OrdinalDefinability

/-!
# Ordinal definability is preserved by first-order definable operations

This file constructs the required first-order formulas.  Renaming tracks
bound variables, finitely many ordinal parameter lists are packed into one
list, and uniquely defined inputs are existentially bound in a formula for
the output.  Preservation of ordinal definability is a conclusion, not a
hypothesis.

For a concrete operational signature, a parameter-free first-order graph
formula must still be supplied for each primitive operation.  This file does
not assert that a particular Quine--Rosser coding has been defined in ZF.
-/

namespace OperationalUniverses.DefinableClosure

open OperationalUniverses.FormulaCompiler
open OperationalUniverses.OrdinalDefinability

universe u v

/-! ## Renaming with correct handling of a newly bound variable -/

def liftRename {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

def rename : {n m : Nat} → (Fin n → Fin m) → Formula n → Formula m
  | _, _, _, .falsum => .falsum
  | _, _, ρ, .equal i j => .equal (ρ i) (ρ j)
  | _, _, ρ, .member i j => .member (ρ i) (ρ j)
  | _, _, ρ, .conj p q => .conj (rename ρ p) (rename ρ q)
  | _, _, ρ, .neg p => .neg (rename ρ p)
  | _, _, ρ, .existsFirst p => .existsFirst (rename (liftRename ρ) p)

theorem extend_liftRename {U : Type u} {n m : Nat} (ρ : Fin n → Fin m)
    (x : U) (v : Assignment U m) :
    (fun i => extend x v (liftRename ρ i)) = extend x (fun i => v (ρ i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem rename_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {n : Nat} (p : Formula n) :
    ∀ {m : Nat} (ρ : Fin n → Fin m) (v : Assignment U m),
      (rename ρ p).holds mem D v ↔ p.holds mem D (fun i => v (ρ i)) := by
  induction p with
  | falsum => intros; rfl
  | equal i j => intros; rfl
  | member i j => intros; rfl
  | conj p q ihp ihq =>
    intro m ρ v
    exact and_congr (ihp ρ v) (ihq ρ v)
  | neg p ih =>
    intro m ρ v
    exact not_congr (ih ρ v)
  | existsFirst p ih =>
    intro m ρ v
    constructor
    · rintro ⟨x, hx, hp⟩
      refine ⟨x, hx, ?_⟩
      have h := (ih (liftRename ρ) (extend x v)).mp hp
      simpa only [extend_liftRename] using h
    · rintro ⟨x, hx, hp⟩
      refine ⟨x, hx, (ih (liftRename ρ) (extend x v)).mpr ?_⟩
      simpa only [extend_liftRename] using hp

/-! ## A common finite list of ordinal parameters -/

def appendAssignment {U : Type u} {n m : Nat}
    (a : Assignment U n) (b : Assignment U m) : Assignment U (n + m) :=
  Fin.addCases a b

theorem append_left_lift {U : Type u} {n m : Nat}
    (a : Assignment U n) (b : Assignment U m) (y : U) :
    (fun i => extend y (appendAssignment a b) (liftRename (Fin.castAdd m) i)) =
      extend y a := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [liftRename, Fin.cases_succ, extend_succ, appendAssignment,
    Fin.addCases_left]

theorem append_right_lift {U : Type u} {n m : Nat}
    (a : Assignment U n) (b : Assignment U m) (y : U) :
    (fun i => extend y (appendAssignment a b) (liftRename (Fin.natAdd n) i)) =
      extend y b := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [liftRename, Fin.cases_succ, extend_succ, appendAssignment,
    Fin.addCases_right]

/-- Finitely many semantic OD definitions can use one common finite ordinal
parameter tuple.  The formulas are explicitly renamed to the enlarged scope. -/
theorem common_parameter_names {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) {n : Nat} (a : Assignment U n)
    (ha : ∀ i, SemanticOD mem isOrdinal (a i)) :
    ∃ (m : Nat) (params : Assignment U m),
      (∀ j, isOrdinal (params j)) ∧
      ∃ names : Fin n → Formula (m + 1),
        ∀ i y, (names i).holds mem (fun _ => True) (extend y params) ↔ y = a i := by
  induction n with
  | zero =>
    refine ⟨0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
      (fun i => Fin.elim0 i), ?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨k, α, p, hα, hp⟩ := ha 0
    obtain ⟨m, β, hβ, qs, hqs⟩ :=
      ih (fun i => a i.succ) (fun i => ha i.succ)
    refine ⟨k + m, appendAssignment α β, ?_,
      Fin.cases (rename (liftRename (Fin.castAdd m)) p)
        (fun i => rename (liftRename (Fin.natAdd k)) (qs i)), ?_⟩
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro t
        simpa only [appendAssignment, Fin.addCases_left] using hα t
      · intro t
        simpa only [appendAssignment, Fin.addCases_right] using hβ t
    · intro i y
      refine Fin.cases ?_ (fun j => ?_) i
      · change (rename (liftRename (Fin.castAdd m)) p).holds mem
          (fun _ => True) (extend y (appendAssignment α β)) ↔ y = a 0
        rw [rename_holds, append_left_lift]
        exact hp y
      · change (rename (liftRename (Fin.natAdd k)) (qs j)).holds mem
          (fun _ => True) (extend y (appendAssignment α β)) ↔ y = a j.succ
        rw [rename_holds, append_right_lift]
        exact hqs j y

/-! ## Explicit finite conjunction and existential binding -/

def allOf {k : Nat} : {n : Nat} → (Fin n → Formula k) → Formula k
  | 0, _ => .neg .falsum
  | n + 1, ps => .conj (ps 0) (allOf (fun i : Fin n => ps i.succ))

theorem allOf_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {k n : Nat} (ps : Fin n → Formula k) (v : Assignment U k) :
    (allOf ps).holds mem D v ↔ ∀ i, (ps i).holds mem D v := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _ h
      exact h
  | succ n ih =>
    constructor
    · rintro ⟨hzero, hrest⟩ i
      exact Fin.cases hzero (fun j => (ih _).mp hrest j) i
    · intro h
      exact ⟨h 0, (ih _).mpr (fun j => h j.succ)⟩

/-- `prepend u v` places the bound variables before the free variables.
The dimension is written `k+n` so recursive existential binding needs no
casts in formula syntax. -/
def prepend {U : Type u} : {n k : Nat} → Assignment U n → Assignment U k →
    Assignment U (k + n)
  | 0, _, _, v => v
  | n + 1, _, a, v => extend (a 0) (prepend (fun i : Fin n => a i.succ) v)

def frontIndex {k : Nat} : (n : Nat) → Fin n → Fin (k + n)
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases 0 (fun j => (frontIndex n j).succ) i

def backIndex {k : Nat} : (n : Nat) → Fin k → Fin (k + n)
  | 0, i => i
  | n + 1, i => (backIndex n i).succ

theorem prepend_front {U : Type u} {n k : Nat} (a : Assignment U n)
    (v : Assignment U k) (i : Fin n) : prepend a v (frontIndex n i) = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases rfl (fun j => ?_) i
    exact ih (fun l => a l.succ) j

theorem prepend_back {U : Type u} {n k : Nat} (a : Assignment U n)
    (v : Assignment U k) (i : Fin k) : prepend a v (backIndex n i) = v i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun l => a l.succ)

def existsMany {k : Nat} : (n : Nat) → Formula (k + n) → Formula k
  | 0, p => p
  | n + 1, p => existsMany n (.existsFirst p)

theorem existsMany_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {k : Nat} (n : Nat) (p : Formula (k + n)) (v : Assignment U k) :
    (existsMany n p).holds mem D v ↔
      ∃ a : Assignment U n, TupleIn D a ∧ p.holds mem D (prepend a v) := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, h⟩
    · rintro ⟨_, _, h⟩
      exact h
  | succ n ih =>
    change (existsMany n (.existsFirst p)).holds mem D v ↔ _
    rw [ih]
    constructor
    · rintro ⟨a, ha, x, hx, hp⟩
      exact ⟨extend x a, tupleIn_extend_iff.mpr ⟨hx, ha⟩, hp⟩
    · rintro ⟨a, ha, hp⟩
      exact ⟨(fun i => a i.succ), (fun i => ha i.succ), a 0, ha 0, hp⟩

/-! ## A graph formula with existentially named inputs -/

def graphRename (n m : Nat) : Fin (n + 1) → Fin ((m + 1) + n) :=
  Fin.cases (backIndex n (0 : Fin (m + 1))) (frontIndex n)

def nameRename {n m : Nat} (i : Fin n) : Fin (m + 1) → Fin ((m + 1) + n) :=
  Fin.cases (frontIndex n i) (fun j => backIndex n j.succ)

theorem graph_assignment {U : Type u} {n m : Nat}
    (a : Assignment U n) (params : Assignment U m) (y : U) :
    (fun i => prepend a (extend y params) (graphRename n m i)) = extend y a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact prepend_back a (extend y params) 0
  · exact prepend_front a (extend y params) j

theorem name_assignment {U : Type u} {n m : Nat}
    (a : Assignment U n) (params : Assignment U m) (y : U) (i : Fin n) :
    (fun j => prepend a (extend y params) (nameRename i j)) = extend (a i) params := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · exact prepend_front a (extend y params) i
  · exact prepend_back a (extend y params) l.succ

/-- The actual output formula: existentially bind the inputs, require each
input to satisfy its ordinal-parameter name, and require the graph formula. -/
def outputFormula {n m : Nat} (graph : Formula (n + 1))
    (names : Fin n → Formula (m + 1)) : Formula (m + 1) :=
  existsMany n (.conj
    (allOf (fun i => rename (nameRename i) (names i)))
    (rename (graphRename n m) graph))

theorem outputFormula_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {n m : Nat} (graph : Formula (n + 1)) (names : Fin n → Formula (m + 1))
    (params : Assignment U m) (y : U) :
    (outputFormula graph names).holds mem D (extend y params) ↔
      ∃ a : Assignment U n, TupleIn D a ∧
        (∀ i, (names i).holds mem D (extend (a i) params)) ∧
        graph.holds mem D (extend y a) := by
  unfold outputFormula
  rw [existsMany_holds]
  constructor
  · rintro ⟨a, ha, hnames, hgraph⟩
    refine ⟨a, ha, ?_, ?_⟩
    · intro i
      have hi := (allOf_holds mem D _ _).mp hnames i
      have hi' := (rename_holds mem D (names i) (nameRename i)
        (prepend a (extend y params))).mp hi
      simpa only [name_assignment] using hi'
    · have hg := (rename_holds mem D graph (graphRename n m)
        (prepend a (extend y params))).mp hgraph
      simpa only [graph_assignment] using hg
  · rintro ⟨a, ha, hnames, hgraph⟩
    refine ⟨a, ha, ?_, ?_⟩
    · apply (allOf_holds mem D _ _).mpr
      intro i
      rw [rename_holds, name_assignment]
      exact hnames i
    · rw [rename_holds, graph_assignment]
      exact hgraph

/-- A parameter-free first-order formula for the graph of a finite-arity
operation.  The only free variables are its output and its inputs. -/
def DefinesFunction {U : Type u} (mem : U → U → Prop) {n : Nat}
    (f : Assignment U n → U) (graph : Formula (n + 1)) : Prop :=
  ∀ a y, graph.holds mem (fun _ => True) (extend y a) ↔ y = f a

def FirstOrderDefinable {U : Type u} (mem : U → U → Prop) {n : Nat}
    (f : Assignment U n → U) : Prop :=
  ∃ graph : Formula (n + 1), DefinesFunction mem f graph

/-- Syntactic preservation theorem.  No OD-preservation premise is used:
the displayed `outputFormula` supplies the new ordinal definition. -/
theorem semanticOD_definable_function {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) {n : Nat} (f : Assignment U n → U)
    (hdef : FirstOrderDefinable mem f) (a : Assignment U n)
    (ha : ∀ i, SemanticOD mem isOrdinal (a i)) :
    SemanticOD mem isOrdinal (f a) := by
  obtain ⟨graph, hgraph⟩ := hdef
  obtain ⟨m, params, ho, names, hnames⟩ := common_parameter_names mem isOrdinal a ha
  refine ⟨m, params, outputFormula graph names, ho, ?_⟩
  intro y
  rw [outputFormula_holds]
  constructor
  · rintro ⟨b, _, hbnames, hbgraph⟩
    have hba : b = a := by
      funext i
      exact (hnames i (b i)).mp (hbnames i)
    subst b
    exact (hgraph a y).mp hbgraph
  · intro hy
    exact ⟨a, (fun _ => True.intro),
      (fun i => (hnames i (a i)).mpr rfl), (hgraph a y).mpr hy⟩

/-- Every designated ordinal names itself using equality and one ordinal
parameter.  No set-theoretic property of the ordinal predicate is needed. -/
theorem ordinal_semanticOD {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) {x : U} (hx : isOrdinal x) :
    SemanticOD mem isOrdinal x := by
  refine ⟨1, (fun _ => x), Formula.equal 0 1, (fun _ => hx), ?_⟩
  intro y
  rfl

theorem constant_semanticOD {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) (x : U)
    (hdef : FirstOrderDefinable mem (fun _ : Assignment U 0 => x)) :
    SemanticOD mem isOrdinal x := by
  exact semanticOD_definable_function mem isOrdinal _ hdef
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem semanticOD_unary {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) (f : U → U)
    (hdef : FirstOrderDefinable mem (fun a : Assignment U 1 => f (a 0)))
    {x : U} (hx : SemanticOD mem isOrdinal x) :
    SemanticOD mem isOrdinal (f x) := by
  exact semanticOD_definable_function mem isOrdinal _ hdef
    (fun _ => x) (fun _ => hx)

theorem semanticOD_binary {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) (f : U → U → U)
    (hdef : FirstOrderDefinable mem (fun a : Assignment U 2 => f (a 0) (a 1)))
    {x y : U} (hx : SemanticOD mem isOrdinal x) (hy : SemanticOD mem isOrdinal y) :
    SemanticOD mem isOrdinal (f x y) := by
  apply semanticOD_definable_function mem isOrdinal _ hdef
    (extend x (fun _ : Fin 1 => y))
  intro i
  exact Fin.cases hx (fun _ => hy) i

/-- The operation-soundness premise used by the global operational
comparison is derived from actual first-order graph definability. -/
theorem signature_operationSound {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) (sig : Signature.{u,v} U)
    (hdef : ∀ s : sig.Symbol, FirstOrderDefinable mem (sig.eval s)) :
    Closed sig (SemanticOD mem isOrdinal) := by
  intro s a ha
  exact semanticOD_definable_function mem isOrdinal (sig.eval s) (hdef s) a ha

end OperationalUniverses.DefinableClosure
