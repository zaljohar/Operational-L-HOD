import ConcreteZF.RankDomains
import OperationalUniverses.RankHierarchy

/-!
# Instantiating the accepted-rank recursion in the actual ZFSet universe

The generic rank-stage predicate is proved equal to actual rank-domain
membership.  Coverage and hereditary-stage exhaustion follow without a
rank-coverage hypothesis.
-/

namespace ConcreteZF.RankHierarchyBridge

open OperationalUniverses

universe u

abbrev setMem (x y : ZFSet.{u}) : Prop := x ∈ y

theorem rankStages_iff_rank (α : Ordinal.{u}) (x : ZFSet.{u}) :
    RankHierarchy.rankStages setMem (fun a b : Ordinal.{u} => a < b) Ordinal.lt_wf α x ↔
      ZFSet.rank x < α := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rw [RankHierarchy.rankStages_eq]
    constructor
    · rintro ⟨β, hβ, hx⟩
      have hr : ZFSet.rank x ≤ β := ZFSet.rank_le_iff.mpr (by
        intro y hy
        exact (ih β hβ y).mp (hx y hy))
      exact hr.trans_lt hβ
    · intro hx
      refine ⟨ZFSet.rank x, hx, ?_⟩
      intro y hy
      exact (ih (ZFSet.rank x) hx y).mpr (ZFSet.rank_lt_of_mem hy)

theorem rankStages_iff_mem_rankDomain (α : Ordinal.{u}) (x : ZFSet.{u}) :
    RankHierarchy.rankStages setMem (fun a b : Ordinal.{u} => a < b) Ordinal.lt_wf α x ↔
      x ∈ rankDomain α :=
  (rankStages_iff_rank α x).trans (mem_rankDomain α x).symm

theorem rankCoverage (x : ZFSet.{u}) :
    ∃ α : Ordinal.{u}, RankHierarchy.rankStages setMem (fun a b : Ordinal.{u} => a < b) Ordinal.lt_wf α x :=
  ⟨Order.succ (ZFSet.rank x), (rankStages_iff_rank _ x).mpr (Order.lt_succ _)⟩

theorem namedStages_iff_mem_and_her (Raw : ZFSet.{u} → Prop)
    (α : Ordinal.{u}) (x : ZFSet.{u}) :
    RankHierarchy.namedStages setMem (fun a b : Ordinal.{u} => a < b) Ordinal.lt_wf Raw α x ↔
      x ∈ rankDomain α ∧ Hereditary.Her setMem Raw x := by
  rw [RankHierarchy.namedStages_iff_rank_and_her, rankStages_iff_mem_rankDomain]

theorem namedStages_exhaust_her (Raw : ZFSet.{u} → Prop) :
    Hereditary.StageUnion
      (RankHierarchy.namedStages setMem (fun a b : Ordinal.{u} => a < b) Ordinal.lt_wf Raw) =
      Hereditary.Her setMem Raw :=
  RankHierarchy.namedStages_exhaust_her setMem (fun a b : Ordinal.{u} => a < b) Ordinal.lt_wf Raw rankCoverage.{u}

end ConcreteZF.RankHierarchyBridge
