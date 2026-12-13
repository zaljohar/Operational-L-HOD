import ConcreteZF.Constructible
import OperationalUniverses.DefinableClosure

/-!
# Explicit syntactic relativization to a set parameter

The extra free variable is the local domain. Every quantifier is restricted
to its members. The correctness theorem holds in any larger class containing
those members; no absoluteness or definability assumption is used.
-/

namespace OperationalUniverses.ConcreteZF.Relativization

open FormulaCompiler

universe u

def appendDomain {U : Type u} {n : Nat} (v : Assignment U n) (A : U) :
    Assignment U (n + 1) := Fin.lastCases A v

@[simp] theorem appendDomain_castSucc {U : Type u} {n : Nat}
    (v : Assignment U n) (A : U) (i : Fin n) :
    appendDomain v A i.castSucc = v i := by simp [appendDomain]

@[simp] theorem appendDomain_last {U : Type u} {n : Nat}
    (v : Assignment U n) (A : U) : appendDomain v A (Fin.last n) = A := by
  simp [appendDomain]

theorem appendDomain_extend {U : Type u} {n : Nat}
    (v : Assignment U n) (A x : U) :
    appendDomain (extend x v) A = extend x (appendDomain v A) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change appendDomain (extend x v) A ((0 : Fin (n + 1)).castSucc) = x
    simp only [appendDomain_castSucc, extend_zero]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · change appendDomain (extend x v) A (Fin.last (n + 1)) =
        extend x (appendDomain v A) (Fin.last n).succ
      rw [appendDomain_last, extend_succ, appendDomain_last]
    · change appendDomain (extend x v) A k.succ.castSucc =
        extend x (appendDomain v A) k.castSucc.succ
      rw [appendDomain_castSucc, extend_succ, extend_succ, appendDomain_castSucc]

def relativize : {n : Nat} → Formula n → Formula (n + 1)
  | _, .falsum => .falsum
  | _, .equal i j => .equal i.castSucc j.castSucc
  | _, .member i j => .member i.castSucc j.castSucc
  | _, .conj p q => .conj (relativize p) (relativize q)
  | _, .neg p => .neg (relativize p)
  | n, .existsFirst p =>
      .existsFirst (.conj (.member 0 (Fin.last (n + 1))) (relativize p))

theorem relativize_holds {U : Type u} (mem : U → U → Prop)
    (D : U → Prop) (A : U) (hA : ∀ x, mem x A → D x)
    {n : Nat} (p : Formula n) (v : Assignment U n) :
    (relativize p).holds mem D (appendDomain v A) ↔
      p.holds mem (fun x => mem x A) v := by
  induction p with
  | falsum => rfl
  | equal i j => simp only [relativize, Formula.holds, appendDomain_castSucc]
  | member i j => simp only [relativize, Formula.holds, appendDomain_castSucc]
  | conj p q ihp ihq => exact and_congr (ihp v) (ihq v)
  | neg p ih => exact not_congr (ih v)
  | existsFirst p ih =>
    simp only [relativize, Formula.holds, extend_zero, ← Fin.succ_last,
      extend_succ, appendDomain_last]
    constructor
    · rintro ⟨x, _, hxA, hp⟩
      refine ⟨x, hxA, (ih (extend x v)).mp ?_⟩
      simpa only [appendDomain_extend] using hp
    · rintro ⟨x, hxA, hp⟩
      refine ⟨x, hA x hxA, hxA, ?_⟩
      simpa only [appendDomain_extend] using (ih (extend x v)).mpr hp

end OperationalUniverses.ConcreteZF.Relativization
