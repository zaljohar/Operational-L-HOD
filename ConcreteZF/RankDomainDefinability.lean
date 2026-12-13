import ConcreteZF.OrdinalCodes
import ConcreteZF.RankDomains
import ConcreteZF.QRDefinability
import OperationalUniverses.OrdinalDefinability

/-!
# A genuine first-order definition of the actual rank domains

The defining formula says that a set of ordered pairs records the powerset-
union recursion through the supplied ordinal parameter.  Existence uses an
actual small range of hierarchy pairs; uniqueness is proved by ordinal
induction.  The formula uses only equality and membership after expanding the
already verified first-order Quine--Rosser pair formula.
-/

noncomputable section

namespace ConcreteZF.RankDomainDefinability

open OperationalUniverses.FormulaCompiler
open OperationalUniverses.DefinableClosure
open OperationalUniverses.SetOperationDefinability
open OperationalUniverses.OrdinalDefinability
open OperationalUniverses.ConcreteZF

universe u

abbrev zmem (x y : ZFSet.{u}) : Prop := x ∈ y
abbrev qpair (x y : ZFSet.{u}) := QR.pair x y

def impFormula {n : Nat} (p q : Formula n) : Formula n :=
  .neg (.conj p (.neg q))

def orFormula {n : Nat} (p q : Formula n) : Formula n :=
  .neg (.conj (.neg p) (.neg q))

theorem imp_holds {n : Nat} (p q : Formula n) (env : Assignment ZFSet.{u} n) :
    (impFormula p q).holds zmem (fun _ => True) env ↔
      (p.holds zmem (fun _ => True) env → q.holds zmem (fun _ => True) env) := by
  classical
  by_cases hp : p.holds zmem (fun _ => True) env <;>
    by_cases hq : q.holds zmem (fun _ => True) env <;>
    simp [impFormula, Formula.holds, hp, hq]

theorem or_holds {n : Nat} (p q : Formula n) (env : Assignment ZFSet.{u} n) :
    (orFormula p q).holds zmem (fun _ => True) env ↔
      (p.holds zmem (fun _ => True) env ∨ q.holds zmem (fun _ => True) env) := by
  classical
  by_cases hp : p.holds zmem (fun _ => True) env <;>
    by_cases hq : q.holds zmem (fun _ => True) env <;>
    simp [orFormula, Formula.holds, hp, hq]

def valueFormula {n : Nat} (f k v : Fin n) : Formula n :=
  .existsFirst (.conj (pairAt QR.pairGraph 0 k.succ v.succ) (.member 0 f.succ))

theorem value_holds {n : Nat} (f k v : Fin n) (env : Assignment ZFSet.{u} n) :
    (valueFormula f k v).holds zmem (fun _ => True) env ↔
      qpair (env k) (env v) ∈ env f := by
  simp only [valueFormula, Formula.holds, true_and,
    pairAt_holds zmem QR.pair QR.pairGraph QR.pairGraph_defines,
    extend_zero, extend_succ, exists_eq_left]

def underFormula {n : Nat} (k a : Fin n) : Formula n :=
  orFormula (.member k a) (.equal k a)

theorem under_holds {n : Nat} (k a : Fin n) (env : Assignment ZFSet.{u} n) :
    (underFormula k a).holds zmem (fun _ => True) env ↔
      env k ∈ env a ∨ env k = env a := by
  rw [underFormula, or_holds]
  rfl

def subsetFormula {n : Nat} (a b : Fin n) : Formula n :=
  forallFormula (impFormula (.member 0 a.succ) (.member 0 b.succ))

theorem subset_holds {n : Nat} (a b : Fin n) (env : Assignment ZFSet.{u} n) :
    (subsetFormula a b).holds zmem (fun _ => True) env ↔ env a ⊆ env b := by
  simp only [subsetFormula, forallFormula_holds, imp_holds, Formula.holds,
    extend_zero, extend_succ]
  rfl

def totalFormula {n : Nat} (f a : Fin n) : Formula n :=
  forallFormula (impFormula (underFormula 0 a.succ)
    (.existsFirst (valueFormula f.succ.succ (0 : Fin (n + 1)).succ 0)))

def stepFormula {n : Nat} (f k v : Fin n) : Formula n :=
  forallFormula (iffFormula (.member 0 v.succ)
    (.existsFirst (.conj (.member 0 k.succ.succ)
      (.existsFirst (.conj
        (valueFormula f.succ.succ.succ (0 : Fin (n + 2)).succ 0)
        (subsetFormula (0 : Fin (n + 1)).succ.succ 0))))))

def recursionFormula {n : Nat} (f a : Fin n) : Formula n :=
  forallFormula (forallFormula (impFormula
    (.conj (underFormula (0 : Fin (n + 1)).succ a.succ.succ)
      (valueFormula f.succ.succ (0 : Fin (n + 1)).succ 0))
    (stepFormula f.succ.succ (0 : Fin (n + 1)).succ 0)))

def TotalUpTo (f a : ZFSet.{u}) : Prop :=
  ∀ k, k ∈ a ∨ k = a → ∃ v, qpair k v ∈ f

def StepAt (f k v : ZFSet.{u}) : Prop :=
  ∀ z, z ∈ v ↔ ∃ l, l ∈ k ∧ ∃ w, qpair l w ∈ f ∧ z ⊆ w

def RecursionUpTo (f a : ZFSet.{u}) : Prop :=
  ∀ k v, (k ∈ a ∨ k = a) → qpair k v ∈ f → StepAt f k v

theorem total_holds {n : Nat} (f a : Fin n) (env : Assignment ZFSet.{u} n) :
    (totalFormula f a).holds zmem (fun _ => True) env ↔ TotalUpTo (env f) (env a) := by
  simp only [totalFormula, forallFormula_holds, imp_holds, under_holds,
    Formula.holds, true_and, value_holds, extend_zero, extend_succ, TotalUpTo]

theorem step_holds {n : Nat} (f k v : Fin n) (env : Assignment ZFSet.{u} n) :
    (stepFormula f k v).holds zmem (fun _ => True) env ↔
      StepAt (env f) (env k) (env v) := by
  simp only [stepFormula, forallFormula_holds, iffFormula_holds, Formula.holds,
    true_and, value_holds, subset_holds, extend_zero, extend_succ, StepAt]

theorem recursion_holds {n : Nat} (f a : Fin n) (env : Assignment ZFSet.{u} n) :
    (recursionFormula f a).holds zmem (fun _ => True) env ↔
      RecursionUpTo (env f) (env a) := by
  simp only [recursionFormula, forallFormula_holds, imp_holds, Formula.holds,
    under_holds, value_holds, step_holds, extend_zero, extend_succ, RecursionUpTo,
    and_imp]

/-- Output variable zero and ordinal parameter variable one. -/
def rankDomainFormula : Formula 2 :=
  .existsFirst (.conj (totalFormula 0 2)
    (.conj (recursionFormula 0 2) (valueFormula 0 2 1)))

theorem rankDomainFormula_holds (y a : ZFSet.{u}) :
    rankDomainFormula.holds zmem (fun _ => True)
      (extend y (fun _ : Fin 1 => a)) ↔
      ∃ f, TotalUpTo f a ∧ RecursionUpTo f a ∧ qpair a y ∈ f := by
  simp only [rankDomainFormula, Formula.holds, true_and, total_holds,
    recursion_holds, value_holds]
  rfl

/-- The semantic defining recurrence for the actual rank domains. -/
theorem rankDomain_recursion (β : Ordinal.{u}) (z : ZFSet.{u}) :
    z ∈ rankDomain β ↔ ∃ γ < β, z ⊆ rankDomain γ := by
  rw [rankDomain_eq, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨W, hW, hzW⟩
    obtain ⟨⟨γ, hγ⟩, he⟩ := ZFSet.mem_range.mp hW
    subst W
    exact ⟨γ, hγ, ZFSet.mem_powerset.mp hzW⟩
  · rintro ⟨γ, hγ, hz⟩
    exact ⟨ZFSet.powerset (rankDomain γ),
      ZFSet.mem_range.mpr ⟨⟨γ, hγ⟩, rfl⟩, ZFSet.mem_powerset.mpr hz⟩

noncomputable def hierarchyPairs (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun β : Set.Iio (Order.succ α) =>
    qpair (ordinalSet β.1) (rankDomain β.1))

theorem pair_mem_hierarchyPairs (α : Ordinal.{u}) (k v : ZFSet.{u}) :
    qpair k v ∈ hierarchyPairs α ↔
      ∃ β ≤ α, k = ordinalSet β ∧ v = rankDomain β := by
  rw [hierarchyPairs, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨β, hβ⟩, hpair⟩
    obtain ⟨hk, hv⟩ := QR.pair_injective hpair
    exact ⟨β, Order.lt_succ_iff.mp hβ, hk.symm, hv.symm⟩
  · rintro ⟨β, hβ, rfl, rfl⟩
    exact ⟨⟨β, Order.lt_succ_iff.mpr hβ⟩, rfl⟩

theorem under_ordinalSet_iff (k : ZFSet.{u}) (α : Ordinal.{u}) :
    k ∈ ordinalSet α ∨ k = ordinalSet α ↔ ∃ β ≤ α, k = ordinalSet β := by
  constructor
  · rintro (hk | hk)
    · obtain ⟨β, hβ, he⟩ := (mem_ordinalSet k α).mp hk
      exact ⟨β, hβ.le, he⟩
    · exact ⟨α, le_rfl, hk⟩
  · rintro ⟨β, hβ, rfl⟩
    rcases lt_or_eq_of_le hβ with h | h
    · exact Or.inl ((ordinalSet_mem_ordinalSet β α).mpr h)
    · exact Or.inr (congrArg ordinalSet h)

theorem hierarchyPairs_total (α : Ordinal.{u}) :
    TotalUpTo (hierarchyPairs α) (ordinalSet α) := by
  intro k hk
  obtain ⟨β, hβ, rfl⟩ := (under_ordinalSet_iff k α).mp hk
  exact ⟨rankDomain β, (pair_mem_hierarchyPairs α _ _).mpr ⟨β, hβ, rfl, rfl⟩⟩

theorem hierarchyPairs_recursion (α : Ordinal.{u}) :
    RecursionUpTo (hierarchyPairs α) (ordinalSet α) := by
  intro k v _ hkv
  obtain ⟨β, hβα, rfl, rfl⟩ := (pair_mem_hierarchyPairs α k v).mp hkv
  intro z
  rw [rankDomain_recursion]
  constructor
  · rintro ⟨γ, hγβ, hz⟩
    exact ⟨ordinalSet γ, (ordinalSet_mem_ordinalSet γ β).mpr hγβ,
      rankDomain γ, (pair_mem_hierarchyPairs α _ _).mpr
        ⟨γ, hγβ.le.trans hβα, rfl, rfl⟩, hz⟩
  · rintro ⟨l, hl, w, hlw, hz⟩
    obtain ⟨γ, hγα, hlcode, hw⟩ := (pair_mem_hierarchyPairs α l w).mp hlw
    subst l
    subst w
    exact ⟨γ, (ordinalSet_mem_ordinalSet γ β).mp hl, hz⟩

/-- Every total solution of the displayed recursion has the actual V-values. -/
theorem recursion_unique (α : Ordinal.{u}) (f : ZFSet.{u})
    (htotal : TotalUpTo f (ordinalSet α))
    (hrec : RecursionUpTo f (ordinalSet α)) :
    ∀ β ≤ α, ∀ v, qpair (ordinalSet β) v ∈ f → v = rankDomain β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβα v hv
    have hs := hrec (ordinalSet β) v
      ((under_ordinalSet_iff _ α).mpr ⟨β, hβα, rfl⟩) hv
    apply ZFSet.ext
    intro z
    rw [hs z, rankDomain_recursion]
    constructor
    · rintro ⟨l, hl, w, hlw, hz⟩
      obtain ⟨γ, hγβ, rfl⟩ := (mem_ordinalSet l β).mp hl
      have hw := ih γ hγβ (hγβ.le.trans hβα) w hlw
      exact ⟨γ, hγβ, hw ▸ hz⟩
    · rintro ⟨γ, hγβ, hz⟩
      have hγα := hγβ.le.trans hβα
      obtain ⟨w, hw⟩ := htotal (ordinalSet γ)
        ((under_ordinalSet_iff _ α).mpr ⟨γ, hγα, rfl⟩)
      have hwe := ih γ hγβ hγα w hw
      exact ⟨ordinalSet γ, (ordinalSet_mem_ordinalSet γ β).mpr hγβ,
        w, hw, hwe.symm ▸ hz⟩

/-- A concrete Formula 2 uniquely defines Vα from the actual ordinal α. -/
theorem rankDomainFormula_defines (α : Ordinal.{u}) (y : ZFSet.{u}) :
    rankDomainFormula.holds zmem (fun _ => True)
      (extend y (fun _ : Fin 1 => ordinalSet α)) ↔ y = rankDomain α := by
  rw [rankDomainFormula_holds]
  constructor
  · rintro ⟨f, ht, hr, hy⟩
    exact recursion_unique α f ht hr α le_rfl y hy
  · intro hy
    subst y
    exact ⟨hierarchyPairs α, hierarchyPairs_total α, hierarchyPairs_recursion α,
      (pair_mem_hierarchyPairs α _ _).mpr ⟨α, le_rfl, rfl, rfl⟩⟩

/-- Every actual rank-domain object is semantically ordinal-definable.
There is no domain-definability or reflection hypothesis. -/
theorem rankDomain_semanticOD (α : Ordinal.{u}) :
    SemanticOD zmem ZFSet.IsOrdinal (rankDomain α) := by
  refine ⟨1, (fun _ => ordinalSet α), rankDomainFormula,
    (fun _ => ordinalSet_isOrdinal α), ?_⟩
  exact rankDomainFormula_defines α

end ConcreteZF.RankDomainDefinability
