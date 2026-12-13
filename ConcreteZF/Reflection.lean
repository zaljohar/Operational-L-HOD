import ConcreteZF.RankDomains
import ConcreteZF.ReflectionLogic
import OperationalUniverses.OrdinalDefinability

/-!
# Ambient rank reflection for the actual ZFSet universe

For each finite first-order formula, existential witnesses over a rank domain
form a small-indexed family.  Their ranks have an ordinal supremum.  A recursive
bound handles all existential subformulas; omega iteration gives a limit rank
at which the formula reflects.  The final ordinal-definition reflection theorem
is derived for the actual recursively constructed rank domains.
-/

namespace ConcreteZF.Reflection

open OperationalUniverses.FormulaCompiler
open OperationalUniverses.OrdinalDefinability
open ReflectionLogic

universe u

abbrev setMem (x y : ZFSet.{u}) : Prop := x ∈ y

def RankPred (α : Ordinal.{u}) (x : ZFSet.{u}) : Prop := ZFSet.rank x < α

abbrev RankedAssignment (α : Ordinal.{u}) (n : Nat) :=
  Fin n → {x : ZFSet.{u} // ZFSet.rank x < α}

abbrev WitnessIndex {n : Nat} (p : Formula (n + 1)) (α : Ordinal.{u}) :=
  {v : RankedAssignment α n //
    ∃ x : ZFSet.{u}, p.holds setMem (fun _ => True)
      (extend x (fun i => (v i).1))}

/-- The ranks of the chosen witnesses form a small ordinal family. -/
noncomputable def existentialBound {n : Nat} (p : Formula (n + 1))
    (α : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ v : WitnessIndex p α, Order.succ (ZFSet.rank (Classical.choose v.2))

theorem existentialBound_spec {n : Nat} (p : Formula (n + 1))
    (α : Ordinal.{u}) (v : Assignment ZFSet.{u} n)
    (hv : TupleIn (RankPred α) v)
    (hex : ∃ x, p.holds setMem (fun _ => True) (extend x v)) :
    ∃ x, RankPred (existentialBound p α) x ∧
      p.holds setMem (fun _ => True) (extend x v) := by
  let w : WitnessIndex p α := ⟨fun i => ⟨v i, hv i⟩, hex⟩
  refine ⟨Classical.choose w.2, ?_, Classical.choose_spec w.2⟩
  show ZFSet.rank (Classical.choose w.2) < existentialBound p α
  apply Order.succ_le_iff.mp
  exact Ordinal.le_iSup
    (fun t : WitnessIndex p α =>
      (Order.succ (ZFSet.rank (Classical.choose t.2)) : Ordinal.{u})) w

/-- A bound for all existential subformulas, computed by formula recursion. -/
noncomputable def closureBound : {n : Nat} → Formula n → Ordinal.{u} → Ordinal.{u}
  | _, .falsum, α => Order.succ α
  | _, .equal _ _, α => Order.succ α
  | _, .member _ _, α => Order.succ α
  | _, .conj p q, α => max (closureBound p α) (closureBound q α)
  | _, .neg p, α => closureBound p α
  | _, .existsFirst p, α => max (closureBound p α) (existentialBound p α)

theorem lt_closureBound {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    α < closureBound p α := by
  induction p with
  | falsum => exact Order.lt_succ α
  | equal i j => exact Order.lt_succ α
  | member i j => exact Order.lt_succ α
  | conj p q ihp ihq => exact ihp.trans_le (le_max_left _ _)
  | neg p ih => exact ih
  | existsFirst p ih => exact ih.trans_le (le_max_left _ _)

theorem closureBound_spec {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    BoundedWitnesses setMem (RankPred α) (RankPred (closureBound p α)) p := by
  induction p with
  | falsum => trivial
  | equal i j => trivial
  | member i j => trivial
  | conj p q ihp ihq =>
    exact ⟨boundedWitnesses_mono_target setMem
      (fun x hx => hx.trans_le (le_max_left _ _)) p ihp,
      boundedWitnesses_mono_target setMem
      (fun x hx => hx.trans_le (le_max_right _ _)) q ihq⟩
  | neg p ih => exact ih
  | existsFirst p ih =>
    refine ⟨?_, boundedWitnesses_mono_target setMem
      (fun x hx => hx.trans_le (le_max_left _ _)) p ih⟩
    intro v hv hex
    obtain ⟨x, hx, hp⟩ := existentialBound_spec p α v hv hex
    exact ⟨x, hx.trans_le (le_max_right _ _), hp⟩

/-- Actual omega iteration of the finite-fragment witness bound. -/
noncomputable def rankSequence {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    Nat → Ordinal.{u}
  | 0 => α
  | k + 1 => closureBound p (rankSequence p α k)

theorem rankSequence_strict {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    StrictMono (rankSequence p α) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact lt_closureBound p (rankSequence p α k)

noncomputable def reflectingOrdinal {n : Nat} (p : Formula n)
    (α : Ordinal.{u}) : Ordinal.{u} := ⨆ k : Nat, rankSequence p α k

theorem rankSequence_lt_reflectingOrdinal {n : Nat} (p : Formula n)
    (α : Ordinal.{u}) (k : Nat) : rankSequence p α k < reflectingOrdinal p α := by
  exact ((rankSequence_strict p α) (Nat.lt_succ_self k)).trans_le
    (Ordinal.le_iSup (rankSequence p α) (k + 1))

theorem lt_reflectingOrdinal {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    α < reflectingOrdinal p α := rankSequence_lt_reflectingOrdinal p α 0

theorem reflectingOrdinal_isLimit {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    Order.IsSuccLimit (reflectingOrdinal p α) := by
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · exact ne_of_gt ((bot_le).trans_lt (lt_reflectingOrdinal p α))
  · intro β hβ
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hβ
    exact (Order.succ_le_iff.mpr hk).trans_lt
      (rankSequence_lt_reflectingOrdinal p α k)

theorem unionRankPred_eq {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    unionDomains (fun k => RankPred (rankSequence p α k)) =
      RankPred (reflectingOrdinal p α) := by
  funext x
  apply propext
  exact Ordinal.lt_iSup_iff.symm

/-- The actual constructed rank reflects the supplied formula on every tuple
of parameters in that rank. -/
theorem reflects_at_reflectingOrdinal {n : Nat} (p : Formula n)
    (α : Ordinal.{u}) (v : Assignment ZFSet.{u} n)
    (hv : TupleIn (RankPred (reflectingOrdinal p α)) v) :
    p.holds setMem (RankPred (reflectingOrdinal p α)) v ↔
      p.holds setMem (fun _ => True) v := by
  rw [← unionRankPred_eq p α] at hv ⊢
  apply reflects_in_union setMem (fun k => RankPred (rankSequence p α k))
    (fun h x hx => hx.trans_le ((rankSequence_strict p α).monotone h)) p
    (fun k => closureBound_spec p (rankSequence p α k)) v hv

theorem reflects_at_rankDomain {n : Nat} (p : Formula n)
    (α : Ordinal.{u}) (v : Assignment ZFSet.{u} n)
    (hv : TupleIn (fun x => x ∈ rankDomain (reflectingOrdinal p α)) v) :
    p.holds setMem (fun x => x ∈ rankDomain (reflectingOrdinal p α)) v ↔
      p.holds setMem (fun _ => True) v := by
  have hd : (fun x : ZFSet.{u} => x ∈ rankDomain (reflectingOrdinal p α)) =
      RankPred (reflectingOrdinal p α) := by
    funext x
    exact propext (mem_rankDomain _ _)
  rw [hd] at hv ⊢
  exact reflects_at_reflectingOrdinal p α v hv

/-- Genuine rank reflection, with no reflection hypothesis. -/
theorem exists_reflecting_limit {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    ∃ θ : Ordinal.{u}, α < θ ∧ Order.IsSuccLimit θ ∧
      ∀ v : Assignment ZFSet.{u} n,
        TupleIn (fun x => x ∈ rankDomain θ) v →
        (p.holds setMem (fun x => x ∈ rankDomain θ) v ↔
          p.holds setMem (fun _ => True) v) :=
  ⟨reflectingOrdinal p α, lt_reflectingOrdinal p α,
    reflectingOrdinal_isLimit p α, reflects_at_rankDomain p α⟩

abbrev LimitOrdinal := {θ : Ordinal.{u} // Order.IsSuccLimit θ}

/-- The ambient-to-local ordinal-definition reflection premise of the
operational OD/HOD proof, now discharged for actual ZFSet rank domains. -/
theorem reflectsOrdinalDefinitions_rankDomains (isOrdinal : ZFSet.{u} → Prop) :
    ReflectsOrdinalDefinitions setMem isOrdinal
      (fun θ : LimitOrdinal.{u} => fun x => x ∈ rankDomain θ.1) := by
  intro x hx
  obtain ⟨n, params, p, ho, hdef⟩ := hx
  let α : Ordinal.{u} :=
    Order.succ (max (ZFSet.rank x) (⨆ i : Fin n, ZFSet.rank (params i)))
  obtain ⟨θ, hαθ, hlimit, hreflect⟩ := exists_reflecting_limit p α
  have hxα : ZFSet.rank x < α :=
    (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hxθ : x ∈ rankDomain θ := (mem_rankDomain θ x).mpr (hxα.trans hαθ)
  have hparams : TupleIn (fun y => y ∈ rankDomain θ) params := by
    intro i
    apply (mem_rankDomain θ (params i)).mpr
    have hi : ZFSet.rank (params i) ≤
        max (ZFSet.rank x) (⨆ j : Fin n, ZFSet.rank (params j)) :=
      (Ordinal.le_iSup (fun j : Fin n => ZFSet.rank (params j)) i).trans
        (le_max_right _ _)
    exact (hi.trans_lt (Order.lt_succ _)).trans hαθ
  refine ⟨⟨θ, hlimit⟩, n, params, p, ho, hparams, hxθ, ?_, ?_⟩
  · exact (hreflect (extend x params)
      (tupleIn_extend_iff.mpr ⟨hxθ, hparams⟩)).mpr ((hdef x).mpr rfl)
  · intro y hy hp
    exact (hdef y).mp ((hreflect (extend y params)
      (tupleIn_extend_iff.mpr ⟨hy, hparams⟩)).mp hp)

end ConcreteZF.Reflection
