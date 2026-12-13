import ConcreteZF.Constructible
import ConcreteZF.Hierarchy

/-!
# Uniform union recurrences for the two actual hierarchies

Each ordinary zero/successor/limit hierarchy can also be written as the union
of the successor outputs at all earlier ordinals.  These concrete equations
are the input for the history-recursion preservation argument.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF

universe u

theorem L_unionRecurrence (α : Ordinal.{u}) (z : ZFSet.{u}) :
    z ∈ Constructibility.L α ↔
      ∃ β < α, z ∈ Constructibility.Def (Constructibility.L β) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    constructor
    · intro hz
      exact False.elim (ZFSet.notMem_empty z (Constructibility.L_zero ▸ hz))
    · rintro ⟨β, hβ, _⟩
      exact False.elim ((not_lt_of_ge (bot_le)) hβ)
  | add_one α _ =>
    constructor
    · intro hz
      change z ∈ Constructibility.L (Order.succ α) at hz
      exact ⟨α, Order.lt_succ α, by simpa only [Constructibility.L_succ] using hz⟩
    · rintro ⟨β, hβ, hz⟩
      have hβ' : Order.succ β ≤ Order.succ α := Order.succ_le_succ
        (Order.lt_succ_iff.mp hβ)
      exact Constructibility.L_monotone _ _ hβ'
        (by simpa only [Constructibility.L_succ] using hz)
  | limit α hα _ =>
    constructor
    · intro hz
      obtain ⟨β, hβ, hzβ⟩ := (Constructibility.mem_L_limit α hα z).mp hz
      exact ⟨β, hβ, by simpa only [Constructibility.L_succ] using
        Constructibility.L_step_subset β hzβ⟩
    · rintro ⟨β, hβ, hz⟩
      exact Constructibility.L_monotone _ _ (hα.succ_lt hβ).le
        (by simpa only [Constructibility.L_succ] using hz)

theorem R_unionRecurrence (ops : StageClosure.SetOps ZFSet.{u})
    (hmem : ops.mem = fun a b => a ∈ b) (α : Ordinal.{u}) (z : ZFSet.{u}) :
    z ∈ R ops α ↔ ∃ β < α, z ∈ relationalHull ops (R ops β) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    constructor
    · intro hz
      exact False.elim (ZFSet.notMem_empty z (R_zero ops ▸ hz))
    · rintro ⟨β, hβ, _⟩
      exact False.elim ((not_lt_of_ge (bot_le)) hβ)
  | add_one α _ =>
    constructor
    · intro hz
      change z ∈ R ops (Order.succ α) at hz
      exact ⟨α, Order.lt_succ α, by simpa only [R_succ] using hz⟩
    · rintro ⟨β, hβ, hz⟩
      have hβ' : Order.succ β ≤ Order.succ α := Order.succ_le_succ
        (Order.lt_succ_iff.mp hβ)
      exact R_monotone ops hmem _ _ hβ' z (by simpa only [R_succ] using hz)
  | limit α hα _ =>
    constructor
    · intro hz
      obtain ⟨β, hβ, hzβ⟩ := (mem_R_limit ops α hα z).mp hz
      refine ⟨β, hβ, ?_⟩
      have h := R_monotone ops hmem β (Order.succ β) (Order.le_succ β) z hzβ
      simpa only [R_succ] using h
    · rintro ⟨β, hβ, hz⟩
      exact R_monotone ops hmem _ _ (hα.succ_lt hβ).le z
        (by simpa only [R_succ] using hz)

end OperationalUniverses.ConcreteZF
