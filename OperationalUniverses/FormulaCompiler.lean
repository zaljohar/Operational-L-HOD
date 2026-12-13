import Std

/-!
# A scoped first-order to finite-arity relational compiler

The source is genuine finite first-order syntax for equality and membership.
The target consists of pullbacks of two binary atomic relations along explicit
coordinate maps, intersection, complement relative to the ambient tuple domain,
and first-coordinate existential projection.  The compiler is proved correct
for every membership relation and every ambient predicate.

The final theorems turn a unique formula definition with designated ordinal
parameters into a relational singleton.  They do not assume an equality
between an operational class and OD.

Scope: this file uses a finite-arity relational language.  The companion
`BinaryLowering` module proves its lowering to binary operations on pair codes
over a pairing-closed domain.  Neither module proves rank reflection or the
unconditional global OD/HOD comparison.
-/

namespace OperationalUniverses.FormulaCompiler

universe u

abbrev Assignment (U : Type u) (n : Nat) := Fin n → U

/-- Prepend the value of the newly bound variable. -/
def extend {U : Type u} {n : Nat} (x : U) (v : Assignment U n) :
    Assignment U (n + 1) :=
  Fin.cases x v

@[simp] theorem extend_zero {U : Type u} {n : Nat}
    (x : U) (v : Assignment U n) : extend x v 0 = x := rfl

@[simp] theorem extend_succ {U : Type u} {n : Nat}
    (x : U) (v : Assignment U n) (i : Fin n) :
    extend x v i.succ = v i := rfl

/-- An assignment is in the ambient finite Cartesian power. -/
def TupleIn {U : Type u} {n : Nat} (D : U → Prop)
    (v : Assignment U n) : Prop := ∀ i, D (v i)

theorem tupleIn_extend_iff {U : Type u} {n : Nat}
    {D : U → Prop} {x : U} {v : Assignment U n} :
    TupleIn D (extend x v) ↔ D x ∧ TupleIn D v := by
  constructor
  · intro h
    exact ⟨h 0, fun i => h i.succ⟩
  · rintro ⟨hx, hv⟩ i
    exact Fin.cases hx (fun j => hv j) i

/-- Intrinsically scoped first-order formulas.  In `existsFirst`, the
newly bound variable has coordinate zero. -/
inductive Formula : Nat → Type where
  | falsum {n : Nat} : Formula n
  | equal {n : Nat} (i j : Fin n) : Formula n
  | member {n : Nat} (i j : Fin n) : Formula n
  | conj {n : Nat} (p q : Formula n) : Formula n
  | neg {n : Nat} (p : Formula n) : Formula n
  | existsFirst {n : Nat} (p : Formula (n + 1)) : Formula n

/-- Formula semantics with all quantified variables ranging over `D`.
Free assignments need not be in `D`; that condition is tracked separately. -/
def Formula.holds {U : Type u} (mem : U → U → Prop) (D : U → Prop) :
    {n : Nat} → Formula n → Assignment U n → Prop
  | _, .falsum, _ => False
  | _, .equal i j, v => v i = v j
  | _, .member i j, v => mem (v i) (v j)
  | _, .conj p q, v => p.holds mem D v ∧ q.holds mem D v
  | _, .neg p, v => ¬ p.holds mem D v
  | _, .existsFirst p, v => ∃ x, D x ∧ p.holds mem D (extend x v)

/-- The two binary atomic relations used by the target language. -/
inductive BinaryAtom where
  | equality
  | membership

def BinaryAtom.holds {U : Type u} (mem : U → U → Prop) :
    BinaryAtom → U → U → Prop
  | .equality, a, b => a = b
  | .membership, a, b => mem a b

/-- The coordinate map selecting `i` and `j` from an `n`-tuple. -/
def coordinates {n : Nat} (i j : Fin n) : Fin 2 → Fin n :=
  Fin.cases i (fun _ => j)

@[simp] theorem coordinates_zero {n : Nat} (i j : Fin n) :
    coordinates i j 0 = i := rfl

@[simp] theorem coordinates_one {n : Nat} (i j : Fin n) :
    coordinates i j 1 = j := rfl

/-- A finite-arity relational expression.  `atomic b c` is the pullback of
binary relation `b` along the coordinate map `c`. -/
inductive RelExpr : Nat → Type where
  | empty {n : Nat} : RelExpr n
  | atomic {n : Nat} (b : BinaryAtom) (c : Fin 2 → Fin n) : RelExpr n
  | inter {n : Nat} (r s : RelExpr n) : RelExpr n
  | complement {n : Nat} (r : RelExpr n) : RelExpr n
  | projectFirst {n : Nat} (r : RelExpr (n + 1)) : RelExpr n

/-- Target semantics.  Complement is relative to `D^n`; projection is
ordinary existential deletion of the first coordinate. -/
def RelExpr.eval {U : Type u} (mem : U → U → Prop) (D : U → Prop) :
    {n : Nat} → RelExpr n → Assignment U n → Prop
  | _, .empty, _ => False
  | _, .atomic b c, v => TupleIn D v ∧ b.holds mem (v (c 0)) (v (c 1))
  | _, .inter r s, v => r.eval mem D v ∧ s.eval mem D v
  | _, .complement r, v => TupleIn D v ∧ ¬ r.eval mem D v
  | _, .projectFirst r, v => ∃ x, r.eval mem D (extend x v)

/-- Every expression denotes a subset of the specified tuple domain. -/
theorem RelExpr.eval_supported {U : Type u} {mem : U → U → Prop}
    {D : U → Prop} {n : Nat} (r : RelExpr n) (v : Assignment U n) :
    r.eval mem D v → TupleIn D v := by
  induction r with
  | empty => exact False.elim
  | atomic b c => exact And.left
  | inter r s ihr _ => exact fun h => ihr v h.1
  | complement r _ => exact And.left
  | projectFirst r ihr =>
      rintro ⟨x, hx⟩
      exact (tupleIn_extend_iff.mp (ihr (extend x v) hx)).2

/-- Structural compilation into concrete finite-arity relational syntax. -/
def compile : {n : Nat} → Formula n → RelExpr n
  | _, .falsum => .empty
  | _, .equal i j => .atomic .equality (coordinates i j)
  | _, .member i j => .atomic .membership (coordinates i j)
  | _, .conj p q => .inter (compile p) (compile q)
  | _, .neg p => .complement (compile p)
  | _, .existsFirst p => .projectFirst (compile p)

/-- Full semantic correctness, including the ambient-domain restriction. -/
theorem compile_correct {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {n : Nat} (p : Formula n) (v : Assignment U n) :
    (compile p).eval mem D v ↔ TupleIn D v ∧ p.holds mem D v := by
  induction p with
  | falsum =>
      constructor
      · exact False.elim
      · exact And.right
  | equal i j => rfl
  | member i j => rfl
  | conj p q ihp ihq =>
      constructor
      · rintro ⟨hp, hq⟩
        exact ⟨(ihp v).mp hp |>.1, (ihp v).mp hp |>.2, (ihq v).mp hq |>.2⟩
      · rintro ⟨hv, hp, hq⟩
        exact ⟨(ihp v).mpr ⟨hv, hp⟩, (ihq v).mpr ⟨hv, hq⟩⟩
  | neg p ih =>
      constructor
      · rintro ⟨hv, hnot⟩
        exact ⟨hv, fun hp => hnot ((ih v).mpr ⟨hv, hp⟩)⟩
      · rintro ⟨hv, hnot⟩
        exact ⟨hv, fun hp => hnot ((ih v).mp hp).2⟩
  | existsFirst p ih =>
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨hdom, hp⟩ := (ih (extend x v)).mp hx
        obtain ⟨hxd, hv⟩ := tupleIn_extend_iff.mp hdom
        exact ⟨hv, x, hxd, hp⟩
      · rintro ⟨hv, x, hxd, hp⟩
        exact ⟨x, (ih (extend x v)).mpr
          ⟨tupleIn_extend_iff.mpr ⟨hxd, hv⟩, hp⟩⟩

theorem compile_correct_on_domain {U : Type u} (mem : U → U → Prop)
    (D : U → Prop) {n : Nat} (p : Formula n) (v : Assignment U n)
    (hv : TupleIn D v) :
    (compile p).eval mem D v ↔ p.holds mem D v := by
  rw [compile_correct]
  exact ⟨And.right, fun hp => ⟨hv, hp⟩⟩

/-- Read a relational expression as first-order syntax. -/
def RelExpr.toFormula : {n : Nat} → RelExpr n → Formula n
  | _, .empty => .falsum
  | _, .atomic .equality c => .equal (c 0) (c 1)
  | _, .atomic .membership c => .member (c 0) (c 1)
  | _, .inter r s => .conj r.toFormula s.toFormula
  | _, .complement r => .neg r.toFormula
  | _, .projectFirst r => .existsFirst r.toFormula

theorem coordinates_reconstruct {n : Nat} (c : Fin 2 → Fin n) :
    coordinates (c 0) (c 1) = c := by
  funext i
  exact Fin.cases rfl
    (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i

/-- Every target expression is the compilation of a genuine formula. -/
theorem RelExpr.compile_toFormula {n : Nat} (r : RelExpr n) :
    compile r.toFormula = r := by
  induction r with
  | empty => rfl
  | atomic b c =>
      cases b <;> simp only [toFormula, compile, coordinates_reconstruct]
  | inter r s ihr ihs => simp only [toFormula, compile, ihr, ihs]
  | complement r ihr => simp only [toFormula, compile, ihr]
  | projectFirst r ihr => simp only [toFormula, compile, ihr]

/-- Reverse semantic adequacy for every finite relational expression. -/
theorem RelExpr.eval_iff_holds {U : Type u} (mem : U → U → Prop)
    (D : U → Prop) {n : Nat} (r : RelExpr n) (v : Assignment U n) :
    r.eval mem D v ↔ TupleIn D v ∧ r.toFormula.holds mem D v := by
  have h := compile_correct mem D r.toFormula v
  rw [r.compile_toFormula] at h
  exact h

/-- Fix all but the first coordinate of an expression. -/
def parameterSection {U : Type u} {n : Nat} (mem : U → U → Prop)
    (D : U → Prop) (r : RelExpr (n + 1)) (params : Assignment U n) :
    U → Prop :=
  fun x => r.eval mem D (extend x params)

theorem compiled_section_iff {U : Type u} (mem : U → U → Prop)
    (D : U → Prop) {n : Nat} (p : Formula (n + 1))
    (params : Assignment U n) (hparams : TupleIn D params) (x : U) :
    parameterSection mem D (compile p) params x ↔
      D x ∧ p.holds mem D (extend x params) := by
  unfold parameterSection
  rw [compile_correct, tupleIn_extend_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, hparams⟩, h.2⟩⟩

/-- A unique definition produces its actual unary singleton relation. -/
theorem compiled_unique_definition {U : Type u} (mem : U → U → Prop)
    (D : U → Prop) {n : Nat} (p : Formula (n + 1))
    (params : Assignment U n) (hparams : TupleIn D params)
    (a : U) (ha : D a) (hdef : p.holds mem D (extend a params))
    (hunique : ∀ x, D x → p.holds mem D (extend x params) → x = a) :
    parameterSection mem D (compile p) params = (fun x => x = a) := by
  funext x
  apply propext
  rw [compiled_section_iff mem D p params hparams]
  constructor
  · rintro ⟨hx, hp⟩
    exact hunique x hx hp
  · intro hxa
    subst x
    exact ⟨ha, hdef⟩

/-- Local semantic naming from designated ordinal parameters.  The predicate
`isOrdinal` is supplied explicitly; no global OD/reflection claim is encoded. -/
def OrdinalFormulaName {U : Type u} (mem : U → U → Prop)
    (D isOrdinal : U → Prop) (a : U) : Prop :=
  ∃ (n : Nat) (params : Assignment U n) (p : Formula (n + 1)),
    (∀ i, isOrdinal (params i)) ∧ TupleIn D params ∧ D a ∧
      p.holds mem D (extend a params) ∧
      ∀ x, D x → p.holds mem D (extend x params) → x = a

/-- Every local ordinal-parameter formula name has a finite relational
expression whose parameter section is exactly the named singleton. -/
theorem ordinal_name_has_relational_singleton {U : Type u}
    (mem : U → U → Prop) (D isOrdinal : U → Prop) (a : U)
    (h : OrdinalFormulaName mem D isOrdinal a) :
    ∃ (n : Nat) (params : Assignment U n) (r : RelExpr (n + 1)),
      (∀ i, isOrdinal (params i)) ∧ TupleIn D params ∧
        parameterSection mem D r params = (fun x => x = a) := by
  obtain ⟨n, params, p, ho, hp, ha, hdef, hu⟩ := h
  exact ⟨n, params, compile p, ho, hp,
    compiled_unique_definition mem D p params hp a ha hdef hu⟩

/-- A local name provided by a finite relational expression and only the
designated ordinal parameters. -/
def OrdinalRelationalName {U : Type u} (mem : U → U → Prop)
    (D isOrdinal : U → Prop) (a : U) : Prop :=
  ∃ (n : Nat) (params : Assignment U n) (r : RelExpr (n + 1)),
    (∀ i, isOrdinal (params i)) ∧ TupleIn D params ∧
      parameterSection mem D r params = (fun x => x = a)

/-- Exact local equivalence, with no reflection or global OD assumption.
The only target-language primitives are the ones declared in `RelExpr`. -/
theorem ordinal_formula_name_iff_relational_name {U : Type u}
    (mem : U → U → Prop) (D isOrdinal : U → Prop) (a : U) :
    OrdinalFormulaName mem D isOrdinal a ↔
      OrdinalRelationalName mem D isOrdinal a := by
  constructor
  · exact ordinal_name_has_relational_singleton mem D isOrdinal a
  · rintro ⟨n, params, r, ho, hp, heq⟩
    have section_iff (x : U) : parameterSection mem D r params x ↔ x = a := by
      rw [heq]
    have haEval : r.eval mem D (extend a params) :=
      (section_iff a).mpr rfl
    obtain ⟨hadom, haformula⟩ := (r.eval_iff_holds mem D (extend a params)).mp haEval
    refine ⟨n, params, r.toFormula, ho, hp,
      (tupleIn_extend_iff.mp hadom).1, haformula, ?_⟩
    intro x hx hformula
    apply (section_iff x).mp
    exact (r.eval_iff_holds mem D (extend x params)).mpr
      ⟨tupleIn_extend_iff.mpr ⟨hx, hp⟩, hformula⟩

end OperationalUniverses.FormulaCompiler
