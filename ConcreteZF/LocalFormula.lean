import ConcreteZF.QRDefinability

/-! Elementary logical rewrites for formulas over a restricted domain. -/

namespace OperationalUniverses.ConcreteZF.LocalFormula

open FormulaCompiler DefinableClosure SetOperationDefinability QR

universe u

theorem forall_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {n : Nat} (p : Formula (n + 1)) (v : Assignment U n) :
    (forallFormula p).holds mem D v ↔ ∀ z, D z → p.holds mem D (extend z v) := by
  classical
  simp only [forallFormula, Formula.holds, not_exists, not_and, not_not]

theorem imp_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {n : Nat} (p q : Formula n) (v : Assignment U n) :
    (impFormula p q).holds mem D v ↔ (p.holds mem D v → q.holds mem D v) := by
  classical
  simp only [impFormula, Formula.holds, not_and, not_not]

theorem or_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {n : Nat} (p q : Formula n) (v : Assignment U n) :
    (orFormula p q).holds mem D v ↔ p.holds mem D v ∨ q.holds mem D v := by
  classical
  simp only [orFormula, Formula.holds, not_and_or, not_not]

theorem iff_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {n : Nat} (p q : Formula n) (v : Assignment U n) :
    (iffFormula p q).holds mem D v ↔ (p.holds mem D v ↔ q.holds mem D v) := by
  classical
  simp only [iffFormula, Formula.holds, not_and, not_not]
  exact iff_def.symm

theorem predAt_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    (p : Formula 1) {n : Nat} (i : Fin n) (v : Assignment U n) :
    (predAt p i).holds mem D v ↔ p.holds mem D (fun _ => v i) :=
  rename_holds mem D p (fun _ => i) v

theorem unaryAt_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    (p : Formula 2) {n : Nat} (out input : Fin n) (v : Assignment U n) :
    (unaryAt p out input).holds mem D v ↔
      p.holds mem D (extend (v out) (fun _ : Fin 1 => v input)) := by
  rw [unaryAt, rename_holds]
  have hv : (fun i => v (Fin.cases out (fun _ => input) i)) =
      extend (v out) (fun _ : Fin 1 => v input) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hv]

theorem comprehension_holds {U : Type u} (mem : U → U → Prop) (D : U → Prop)
    {n : Nat} (body : Formula (n + 1)) (a : Assignment U n) (y : U) :
    (comprehensionGraph body).holds mem D (extend y a) ↔
      ∀ z, D z → (mem z y ↔ body.holds mem D (extend z a)) := by
  simp only [comprehensionGraph, forall_holds, iff_holds,
    rename_holds, skipOutput_assignment, Formula.holds, extend_zero, extend_succ]
  rfl

end OperationalUniverses.ConcreteZF.LocalFormula
