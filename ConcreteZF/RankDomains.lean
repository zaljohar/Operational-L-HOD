import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Actual von Neumann rank domains in mathlib's ZFSet universe

The domain sets are constructed by well-founded ordinal recursion.  Their
membership predicate is proved to be the strict ordinal-rank bound; no rank
domain existence or coverage assumption is used.
-/

namespace ConcreteZF

universe u

/-- The actual von Neumann hierarchy of small ZF sets. -/
noncomputable def rankDomain : Ordinal.{u} → ZFSet.{u} :=
  Ordinal.lt_wf.fix fun α below =>
    ZFSet.sUnion (ZFSet.range fun β : Set.Iio α =>
      ZFSet.powerset (below β.1 β.2))

theorem rankDomain_eq (α : Ordinal.{u}) :
    rankDomain α = ZFSet.sUnion (ZFSet.range fun β : Set.Iio α =>
      ZFSet.powerset (rankDomain β.1)) := by
  exact WellFounded.fix_eq Ordinal.lt_wf _ α

/-- The recursively constructed domain is exactly the sets of rank below α. -/
theorem mem_rankDomain (α : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ rankDomain α ↔ ZFSet.rank x < α := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rw [rankDomain_eq]
    constructor
    · intro hx
      obtain ⟨Y, hY, hxY⟩ := ZFSet.mem_sUnion.mp hx
      obtain ⟨β, hβ⟩ := ZFSet.mem_range.mp hY
      subst Y
      have hsub := ZFSet.mem_powerset.mp hxY
      have hr : ZFSet.rank x ≤ β.1 := ZFSet.rank_le_iff.mpr (by
        intro y hy
        exact (ih β.1 β.2 y).mp (hsub hy))
      exact hr.trans_lt β.2
    · intro hx
      apply ZFSet.mem_sUnion.mpr
      refine ⟨ZFSet.powerset (rankDomain (ZFSet.rank x)), ?_, ?_⟩
      · exact ZFSet.mem_range.mpr ⟨⟨ZFSet.rank x, hx⟩, rfl⟩
      · apply ZFSet.mem_powerset.mpr
        intro y hy
        exact (ih (ZFSet.rank x) hx y).mpr (ZFSet.rank_lt_of_mem hy)

theorem rankDomain_mono {α β : Ordinal.{u}} (h : α ≤ β) :
    rankDomain α ⊆ rankDomain β := by
  intro x hx
  exact (mem_rankDomain β x).mpr (((mem_rankDomain α x).mp hx).trans_le h)

theorem rankDomain_transitive {α : Ordinal.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ rankDomain α) (hy : y ∈ x) : y ∈ rankDomain α := by
  exact (mem_rankDomain α y).mpr
    ((ZFSet.rank_lt_of_mem hy).trans ((mem_rankDomain α x).mp hx))

theorem rankDomain_covers (x : ZFSet.{u}) :
    x ∈ rankDomain (Order.succ (ZFSet.rank x)) := by
  exact (mem_rankDomain _ x).mpr (Order.lt_succ _)

/-- Every bounded rank segment is small in the same universe as its ordinals. -/
instance small_rankSegment (α : Ordinal.{u}) :
    Small.{u} {x : ZFSet.{u} // ZFSet.rank x < α} := by
  let f : {x : ZFSet.{u} // ZFSet.rank x < α} → (rankDomain α) :=
    fun x => ⟨x.1, (mem_rankDomain α x.1).mpr x.2⟩
  exact small_of_injective (f := f) (by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : (rankDomain α) => z.1) h)

end ConcreteZF
