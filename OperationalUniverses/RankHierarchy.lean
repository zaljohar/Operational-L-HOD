import OperationalUniverses.Hereditary

/-!
An actual well-founded recursion for ambient rank stages and the stages that
accept only members of a specified class.  The comparison is proved for every
membership relation and every well-founded index relation.  Identifying the
index with all ordinals and proving rank coverage are separate instantiation
obligations; neither is silently assumed by the definitions.
-/
namespace OperationalUniverses.RankHierarchy

open Hereditary
universe u v

variable {U : Type u} {I : Type v}

def rankStages (mem : U → U → Prop) (lt : I → I → Prop)
    (wf : WellFounded lt) : I → Pred U :=
  wf.fix fun a rec x => ∃ b, ∃ h : lt b a, ∀ y, mem y x → rec b h y

def namedStages (mem : U → U → Prop) (lt : I → I → Prop)
    (wf : WellFounded lt) (Raw : Pred U) : I → Pred U :=
  wf.fix fun a rec x =>
    ∃ b, ∃ h : lt b a, Raw x ∧ ∀ y, mem y x → rec b h y

theorem rankStages_eq (mem : U → U → Prop) (lt : I → I → Prop)
    (wf : WellFounded lt) (a : I) (x : U) :
    rankStages mem lt wf a x ↔
      ∃ b, lt b a ∧ ∀ y, mem y x → rankStages mem lt wf b y := by
  unfold rankStages
  rw [WellFounded.fix_eq]
  constructor
  · rintro ⟨b, h, hb⟩
    exact ⟨b, h, hb⟩
  · rintro ⟨b, h, hb⟩
    exact ⟨b, h, hb⟩

theorem namedStages_eq (mem : U → U → Prop) (lt : I → I → Prop)
    (wf : WellFounded lt) (Raw : Pred U) (a : I) (x : U) :
    namedStages mem lt wf Raw a x ↔
      ∃ b, lt b a ∧ Raw x ∧ ∀ y, mem y x → namedStages mem lt wf Raw b y := by
  unfold namedStages
  rw [WellFounded.fix_eq]
  constructor
  · rintro ⟨b, h, hb⟩
    exact ⟨b, h, hb⟩
  · rintro ⟨b, h, hb⟩
    exact ⟨b, h, hb⟩

/-- The hereditary condition is exactly what the accepted-rank recursion
computes.  This theorem does not presuppose that `Raw` is OD. -/
theorem namedStages_iff_rank_and_her
    (mem : U → U → Prop) (lt : I → I → Prop)
    (wf : WellFounded lt) (Raw : Pred U) :
    ∀ a x, namedStages mem lt wf Raw a x ↔
      rankStages mem lt wf a x ∧ Her mem Raw x := by
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro x
    constructor
    · intro hx
      obtain ⟨b, hba, hraw, hchildren⟩ := (namedStages_eq mem lt wf Raw a x).mp hx
      have hc : ∀ y, mem y x →
          rankStages mem lt wf b y ∧ Her mem Raw y := by
        intro y hy
        exact (ih b hba y).mp (hchildren y hy)
      refine ⟨(rankStages_eq mem lt wf a x).mpr ⟨b, hba, ?_⟩, ?_⟩
      · intro y hy
        exact (hc y hy).1
      · exact (her_iff_self_and_children x).mpr
          ⟨hraw, fun y hy => (hc y hy).2⟩
    · intro hx
      obtain ⟨b, hba, hchildren⟩ := (rankStages_eq mem lt wf a x).mp hx.1
      apply (namedStages_eq mem lt wf Raw a x).mpr
      refine ⟨b, hba, her_self hx.2, ?_⟩
      intro y hy
      exact (ih b hba y).mpr ⟨hchildren y hy, her_child hx.2 hy⟩

theorem namedStages_exhaust_her
    (mem : U → U → Prop) (lt : I → I → Prop)
    (wf : WellFounded lt) (Raw : Pred U)
    (rankCoverage : ∀ x, ∃ a, rankStages mem lt wf a x) :
    StageUnion (namedStages mem lt wf Raw) = Her mem Raw := by
  funext x
  apply propext
  constructor
  · rintro ⟨a, ha⟩
    exact ((namedStages_iff_rank_and_her mem lt wf Raw a x).mp ha).2
  · intro hx
    obtain ⟨a, ha⟩ := rankCoverage x
    exact ⟨a, (namedStages_iff_rank_and_her mem lt wf Raw a x).mpr ⟨ha, hx⟩⟩

end OperationalUniverses.RankHierarchy
