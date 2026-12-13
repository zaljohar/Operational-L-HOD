import ConcreteZF.QuineRosser
import ConcreteZF.RankDomains
import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Rank control for the concrete Quine--Rosser coding

The point shift raises rank by at most one.  Consequently each tag raises
rank by at most one, and a QR pair has rank at most the maximum of the
successor ranks of its two inputs.  Every nonzero limit-rank domain is
therefore closed under this actual pair coding.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.QR

universe u

open Ordinal Order

attribute [local instance] Classical.allZFSetDefinable

theorem rank_natSet (n : Nat) : ZFSet.rank (natSet.{u} n) = (n : Ordinal.{u}) := by
  induction n with
  | zero => exact ZFSet.rank_empty
  | succ n ih =>
    simp only [natSet, ZFSet.rank_insert, ih, Ordinal.natCast_succ]
    exact max_eq_left (le_succ _)

theorem rank_shift_le (x : ZFSet.{u}) : ZFSet.rank (shift x) ≤ succ (ZFSet.rank x) := by
  classical
  by_cases hf : Finite x
  · rw [shift_of_finite hf, ZFSet.rank_insert]
    exact max_le le_rfl (le_succ _)
  · rw [shift_of_nonfinite hf]
    exact le_succ _

theorem rank_le_shift (x : ZFSet.{u}) : ZFSet.rank x ≤ ZFSet.rank (shift x) := by
  classical
  by_cases hf : Finite x
  · rw [shift_of_finite hf, ZFSet.rank_insert]
    exact le_max_right _ _
  · rw [shift_of_nonfinite hf]

/-- An image of a set under a function raising point ranks by at most one
raises the set rank by at most one. -/
theorem rank_image_le_succ (f : ZFSet.{u} → ZFSet.{u})
    (hf : ∀ y, ZFSet.rank (f y) ≤ succ (ZFSet.rank y)) (x : ZFSet.{u}) :
    ZFSet.rank (ZFSet.image f x) ≤ succ (ZFSet.rank x) := by
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := ZFSet.mem_image.mp hz
  exact lt_of_le_of_lt ((hf y).trans (succ_le_of_lt (ZFSet.rank_lt_of_mem hy)))
    (lt_succ _)

theorem rank_tag0_le (x : ZFSet.{u}) : ZFSet.rank (tag0 x) ≤ succ (ZFSet.rank x) :=
  rank_image_le_succ shift rank_shift_le x

theorem rank_tag1_le (x : ZFSet.{u}) : ZFSet.rank (tag1 x) ≤ succ (ZFSet.rank x) := by
  rw [tag1, ZFSet.rank_insert, ZFSet.rank_empty]
  exact max_le (succ_le_succ (bot_le)) (rank_tag0_le x)

/-- Uniform rank bound for actual QR pairs; no closure property is assumed. -/
theorem rank_pair_le (a b : ZFSet.{u}) :
    ZFSet.rank (pair a b) ≤ max (succ (ZFSet.rank a)) (succ (ZFSet.rank b)) := by
  rw [pair, ZFSet.rank_union]
  exact max_le_max (rank_image_le_succ tag0 rank_tag0_le a)
    (rank_image_le_succ tag1 rank_tag1_le b)

theorem pair_rank_lt_of_isLimit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {a b : ZFSet.{u}} (ha : ZFSet.rank a < o) (hb : ZFSet.rank b < o) :
    ZFSet.rank (pair a b) < o :=
  lt_of_le_of_lt (rank_pair_le a b) (max_lt (ho.succ_lt ha) (ho.succ_lt hb))

theorem pair_mem_rankDomain {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {a b : ZFSet.{u}} (ha : a ∈ _root_.ConcreteZF.rankDomain o)
    (hb : b ∈ _root_.ConcreteZF.rankDomain o) :
    pair a b ∈ _root_.ConcreteZF.rankDomain o := by
  apply (_root_.ConcreteZF.mem_rankDomain o (pair a b)).mpr
  exact pair_rank_lt_of_isLimit ho
    ((_root_.ConcreteZF.mem_rankDomain o a).mp ha)
    ((_root_.ConcreteZF.mem_rankDomain o b).mp hb)

theorem empty_mem_rankDomain {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    (∅ : ZFSet.{u}) ∈ _root_.ConcreteZF.rankDomain o := by
  apply (_root_.ConcreteZF.mem_rankDomain o ∅).mpr
  simpa only [ZFSet.rank_empty] using ho.pos

theorem rank_unshift_le {x : ZFSet.{u}} (hx : x ≠ ∅) :
    ZFSet.rank (unshift x) ≤ ZFSet.rank x := by
  have h := rank_le_shift (unshift x)
  rw [shift_unshift hx] at h
  exact h

theorem rank_untag_le (x : ZFSet.{u}) : ZFSet.rank (untag x) ≤ ZFSet.rank x := by
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := ZFSet.mem_image.mp hz
  obtain ⟨hyx, hy0⟩ := ZFSet.mem_sep.mp hy
  exact lt_of_le_of_lt (rank_unshift_le hy0) (ZFSet.rank_lt_of_mem hyx)

theorem rank_fst_le (x : ZFSet.{u}) : ZFSet.rank (fst x) ≤ ZFSet.rank x := by
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := ZFSet.mem_image.mp hz
  exact lt_of_le_of_lt (rank_untag_le y) (ZFSet.rank_lt_of_mem (ZFSet.mem_sep.mp hy).1)

theorem rank_snd_le (x : ZFSet.{u}) : ZFSet.rank (snd x) ≤ ZFSet.rank x := by
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := ZFSet.mem_image.mp hz
  exact lt_of_le_of_lt (rank_untag_le y) (ZFSet.rank_lt_of_mem (ZFSet.mem_sep.mp hy).1)

end OperationalUniverses.ConcreteZF.QR
