import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Von Neumann ordinal objects inside ZFSet

The embedding is constructed by actual small ordinal recursion.  It connects
mathlib's ordinal indices with ordinal parameters that are actual set objects.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF

universe u

def ordinalSet : Ordinal.{u} → ZFSet.{u} :=
  Ordinal.lt_wf.fix fun α below =>
    ZFSet.range (fun β : Set.Iio α => below β.1 β.2)

theorem ordinalSet_eq (α : Ordinal.{u}) :
    ordinalSet α = ZFSet.range (fun β : Set.Iio α => ordinalSet β.1) :=
  WellFounded.fix_eq Ordinal.lt_wf _ α

theorem mem_ordinalSet (x : ZFSet.{u}) (α : Ordinal.{u}) :
    x ∈ ordinalSet α ↔ ∃ β < α, x = ordinalSet β := by
  rw [ordinalSet_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨β, hβ⟩, hx⟩
    exact ⟨β, hβ, hx.symm⟩
  · rintro ⟨β, hβ, hx⟩
    exact ⟨⟨β, hβ⟩, hx.symm⟩

@[simp] theorem rank_ordinalSet (α : Ordinal.{u}) :
    ZFSet.rank (ordinalSet α) = α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply le_antisymm
    · apply ZFSet.rank_le_iff.mpr
      intro y hy
      obtain ⟨β, hβ, rfl⟩ := (mem_ordinalSet y α).mp hy
      rw [ih β hβ]
      exact hβ
    · apply le_of_not_gt
      intro hlt
      have hm : ordinalSet (ZFSet.rank (ordinalSet α)) ∈ ordinalSet α :=
        (mem_ordinalSet _ α).mpr ⟨_, hlt, rfl⟩
      have hbad := ZFSet.rank_lt_of_mem hm
      rw [ih _ hlt] at hbad
      exact (lt_irrefl _) hbad

theorem ordinalSet_injective : Function.Injective (ordinalSet : Ordinal.{u} → ZFSet.{u}) := by
  intro α β h
  have he := congrArg ZFSet.rank h
  simpa only [rank_ordinalSet] using he

@[simp] theorem ordinalSet_mem_ordinalSet (α β : Ordinal.{u}) :
    ordinalSet α ∈ ordinalSet β ↔ α < β := by
  rw [mem_ordinalSet]
  constructor
  · rintro ⟨γ, hγ, he⟩
    exact ordinalSet_injective he ▸ hγ
  · intro h
    exact ⟨α, h, rfl⟩

theorem ordinalSet_transitive (α : Ordinal.{u}) : (ordinalSet α).IsTransitive := by
  intro x hx y hy
  obtain ⟨β, hβα, rfl⟩ := (mem_ordinalSet x α).mp hx
  obtain ⟨γ, hγβ, rfl⟩ := (mem_ordinalSet y β).mp hy
  exact (ordinalSet_mem_ordinalSet γ α).mpr (hγβ.trans hβα)

theorem ordinalSet_isOrdinal (α : Ordinal.{u}) : (ordinalSet α).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
  refine ⟨ordinalSet_transitive α, ?_⟩
  intro y hy
  obtain ⟨β, _, rfl⟩ := (mem_ordinalSet y α).mp hy
  exact ordinalSet_transitive β

@[simp] theorem ordinalSet_zero : ordinalSet (0 : Ordinal.{u}) = ∅ := by
  apply ZFSet.ext
  intro x
  rw [mem_ordinalSet]
  constructor
  · rintro ⟨β, hβ, _⟩
    exact False.elim ((not_lt_of_ge (bot_le)) hβ)
  · intro h
    exact False.elim (ZFSet.notMem_empty x h)

/-- Every actual ordinal set is its rank's von Neumann code. -/
theorem ordinalSet_rank_of_isOrdinal (x : ZFSet.{u}) (hx : x.IsOrdinal) :
    ordinalSet (ZFSet.rank x) = x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨β, hβ, rfl⟩ := (mem_ordinalSet z (ZFSet.rank x)).mp hz
      obtain ⟨y, hy, hβy⟩ := ZFSet.lt_rank_iff.mp hβ
      have hycode := ih y hy (hx.mem hy)
      rcases lt_or_eq_of_le hβy with hlt | heq
      · have hm : ordinalSet β ∈ y := by
          rw [← hycode]
          exact (ordinalSet_mem_ordinalSet _ _).mpr hlt
        exact hx.isTransitive y hy hm
      · simpa only [heq, hycode] using hy
    · intro hz
      have hzcode := ih z hz (hx.mem hz)
      exact (mem_ordinalSet z (ZFSet.rank x)).mpr
        ⟨ZFSet.rank z, ZFSet.rank_lt_of_mem hz, hzcode.symm⟩

end OperationalUniverses.ConcreteZF
