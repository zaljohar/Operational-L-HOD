import ConcreteZF.RankHierarchyBridge
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Actual set-valued accepted-rank stages

The recursive predicate from the operational core is realized by actual ZF
sets.  Its successor equation is exactly `Raw ∩ powerset(previous stage)`;
limits are actual unions.  Applying this to operational ordinal naming gives
the requested hereditary hierarchy without mentioning semantic HOD in its
definition.
-/

noncomputable section
open scoped ZFSet
namespace OperationalUniverses.ConcreteZF

universe u

abbrev acceptedPredicate (Raw : ZFSet.{u} → Prop) (α : Ordinal.{u}) :
    ZFSet.{u} → Prop :=
  RankHierarchy.namedStages (fun x y => x ∈ y) (fun a b : Ordinal.{u} => a < b)
    Ordinal.lt_wf Raw α

def acceptedStage (Raw : ZFSet.{u} → Prop) (α : Ordinal.{u}) : ZFSet.{u} :=
  (_root_.ConcreteZF.rankDomain α).sep (acceptedPredicate Raw α)

theorem mem_acceptedStage (Raw : ZFSet.{u} → Prop) (α : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ acceptedStage Raw α ↔ acceptedPredicate Raw α x := by
  constructor
  · intro hx
    exact (ZFSet.mem_sep.mp hx).2
  · intro hx
    exact ZFSet.mem_sep.mpr
      ⟨(_root_.ConcreteZF.RankHierarchyBridge.namedStages_iff_mem_and_her Raw α x).mp hx |>.1,
        hx⟩

theorem mem_acceptedStage_iff (Raw : ZFSet.{u} → Prop) (α : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ acceptedStage Raw α ↔ x ∈ _root_.ConcreteZF.rankDomain α ∧
      Hereditary.Her (fun x y => x ∈ y) Raw x := by
  rw [mem_acceptedStage]
  exact _root_.ConcreteZF.RankHierarchyBridge.namedStages_iff_mem_and_her Raw α x

theorem acceptedStage_zero (Raw : ZFSet.{u} → Prop) : acceptedStage Raw 0 = ∅ := by
  apply ZFSet.ext
  intro x
  rw [mem_acceptedStage_iff, _root_.ConcreteZF.mem_rankDomain]
  constructor
  · rintro ⟨h, _⟩
    exact False.elim ((not_lt_of_ge (bot_le)) h)
  · intro h
    exact False.elim (ZFSet.notMem_empty x h)

theorem mem_acceptedStage_succ (Raw : ZFSet.{u} → Prop) (α : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ acceptedStage Raw (Order.succ α) ↔ Raw x ∧ x ⊆ acceptedStage Raw α := by
  rw [mem_acceptedStage_iff, _root_.ConcreteZF.mem_rankDomain]
  constructor
  · rintro ⟨hrank, hher⟩
    refine ⟨Hereditary.her_self hher, ?_⟩
    intro y hy
    apply (mem_acceptedStage_iff Raw α y).mpr
    refine ⟨?_, Hereditary.her_child hher hy⟩
    apply (_root_.ConcreteZF.mem_rankDomain α y).mpr
    exact (ZFSet.rank_le_iff.mp (Order.lt_succ_iff.mp hrank)) hy
  · rintro ⟨hraw, hsub⟩
    have hchildren : ∀ y, y ∈ x →
        Hereditary.Her (fun x y => x ∈ y) Raw y := by
      intro y hy
      exact ((mem_acceptedStage_iff Raw α y).mp (hsub hy)).2
    refine ⟨?_, (Hereditary.her_iff_self_and_children x).mpr ⟨hraw, hchildren⟩⟩
    apply Order.lt_succ_iff.mpr
    apply ZFSet.rank_le_iff.mpr
    intro y hy
    exact (_root_.ConcreteZF.mem_rankDomain α y).mp
      (((mem_acceptedStage_iff Raw α y).mp (hsub hy)).1)

theorem acceptedStage_succ (Raw : ZFSet.{u} → Prop) (α : Ordinal.{u}) :
    acceptedStage Raw (Order.succ α) = (ZFSet.powerset (acceptedStage Raw α)).sep Raw := by
  apply ZFSet.ext
  intro x
  rw [mem_acceptedStage_succ, ZFSet.mem_sep, ZFSet.mem_powerset]
  exact and_comm

theorem mem_acceptedStage_limit (Raw : ZFSet.{u} → Prop)
    (δ : Ordinal.{u}) (hδ : Order.IsSuccLimit δ) (x : ZFSet.{u}) :
    x ∈ acceptedStage Raw δ ↔ ∃ β < δ, x ∈ acceptedStage Raw β := by
  constructor
  · intro hx
    obtain ⟨hrank, hher⟩ := (mem_acceptedStage_iff Raw δ x).mp hx
    have hlt := (_root_.ConcreteZF.mem_rankDomain δ x).mp hrank
    refine ⟨Order.succ (ZFSet.rank x), hδ.succ_lt hlt, ?_⟩
    exact (mem_acceptedStage_iff Raw _ x).mpr
      ⟨_root_.ConcreteZF.rankDomain_covers x, hher⟩
  · rintro ⟨β, hβ, hx⟩
    obtain ⟨hrank, hher⟩ := (mem_acceptedStage_iff Raw β x).mp hx
    exact (mem_acceptedStage_iff Raw δ x).mpr
      ⟨_root_.ConcreteZF.rankDomain_mono hβ.le hrank, hher⟩

theorem acceptedStage_limit (Raw : ZFSet.{u} → Prop)
    (δ : Ordinal.{u}) (hδ : Order.IsSuccLimit δ) :
    acceptedStage Raw δ = ⋃₀ ZFSet.range
      (fun β : Set.Iio δ => acceptedStage Raw β.1) := by
  apply ZFSet.ext
  intro x
  rw [mem_acceptedStage_limit Raw δ hδ, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨β, hβ, hx⟩
    exact ⟨acceptedStage Raw β, ZFSet.mem_range.mpr ⟨⟨β, hβ⟩, rfl⟩, hx⟩
  · rintro ⟨Y, hY, hx⟩
    obtain ⟨β, rfl⟩ := ZFSet.mem_range.mp hY
    exact ⟨β.1, β.2, hx⟩

theorem acceptedStage_exhausts (Raw : ZFSet.{u} → Prop) (x : ZFSet.{u}) :
    (∃ α : Ordinal.{u}, x ∈ acceptedStage Raw α) ↔
      Hereditary.Her (fun x y => x ∈ y) Raw x := by
  constructor
  · rintro ⟨α, hx⟩
    exact ((mem_acceptedStage_iff Raw α x).mp hx).2
  · intro h
    exact ⟨Order.succ (ZFSet.rank x), (mem_acceptedStage_iff Raw _ x).mpr
      ⟨_root_.ConcreteZF.rankDomain_covers x, h⟩⟩

end OperationalUniverses.ConcreteZF
