import ConcreteZF.Relativization
import ConcreteZF.RelationalReflection

/-!
# Definable subsets of a relational-universe set

This proves a genuine local comparison with the independent `Def` operation:
if A belongs to the actual relational universe, every member of Def(A) does
too.  It does not infer that the whole set Def(A) belongs to that universe;
that stronger collection statement needs a uniform code for definitions.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF

open FormulaCompiler Relativization Constructibility

universe u

/-- Local first-order separation over any set in the relational universe.
The parameters need only belong to the class, not to the local set A. -/
theorem relationalUniverse_localSeparation {n : Nat} (p : Formula (n + 1))
    (params : Assignment ZFSet.{u} n) (hparams : TupleIn RelationalUniverse params)
    (A : ZFSet.{u}) (hA : RelationalUniverse A) :
    RelationalUniverse (ZFSet.sep
      (fun x => p.holds (fun a b => a ∈ b) (fun x => x ∈ A)
        (extend x params)) A) := by
  have hparams' : TupleIn RelationalUniverse (appendDomain params A) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [appendDomain_last] using hA
    · simpa only [appendDomain_castSucc] using hparams j
  have hs := RelationalReflection.separation (relativize p)
    (appendDomain params A) hparams' A hA
  have he : ZFSet.sep
      (fun x => (relativize p).holds (fun a b => a ∈ b) RelationalUniverse
        (extend x (appendDomain params A))) A =
      ZFSet.sep (fun x => p.holds (fun a b => a ∈ b) (fun x => x ∈ A)
        (extend x params)) A := by
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_sep]
    apply and_congr_right
    intro _
    rw [← appendDomain_extend]
    exact relativize_holds (fun a b => a ∈ b) RelationalUniverse A
      (fun _ hx => relationalUniverse_transitive hA hx) p (extend x params)
  exact he ▸ hs

/-- Every independently first-order definable subset of A is generated
somewhere in the original hierarchy, whenever A itself is generated. -/
theorem mem_Def_relationalUniverse {A Y : ZFSet.{u}}
    (hA : RelationalUniverse A) (hY : Y ∈ Def A) : RelationalUniverse Y := by
  obtain ⟨n, params, p, hparams, hYdef⟩ := (mem_Def_iff_formula A Y).mp hY
  have hs := relationalUniverse_localSeparation p params
    (fun i => relationalUniverse_transitive hA (hparams i)) A hA
  have he : ZFSet.sep
      (fun x => p.holds (fun a b => a ∈ b) (fun x => x ∈ A)
        (extend x params)) A = Y := by
    apply ZFSet.ext
    intro x
    exact ZFSet.mem_sep.trans (hYdef x).symm
  exact he ▸ hs

end OperationalUniverses.ConcreteZF
