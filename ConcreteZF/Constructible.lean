import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.Ordinal.Family
import OperationalUniverses.FormulaCompiler
import OperationalUniverses.Hereditary

/-!
# An independent definability hierarchy on actual ZF sets

`Def X` is the set of subsets of `X` definable over `(X, ∈)` by genuine
finite first-order formulas with finite tuples of parameters from `X`.
It is constructed as an actual `ZFSet.range` of separation outputs.

`L` is the actual ordinal recursion with successor `Def` and limit unions.
`Constructible` is the union of these stages, independently of the relational
generation rules.  Its transitivity, cumulativity and set-sized stage bounds
are proved here; equality with the operational hierarchy is not assumed.
-/

noncomputable section
open scoped ZFSet

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler
open Set Order

universe u

/-- A small type of formulas with their finite tuples of local parameters. -/
abbrev Name (X : ZFSet.{u}) : Type u :=
  Σ n : Nat, Formula (n + 1) × (Fin n → Shrink.{u} X)

def nameParams (X : ZFSet.{u}) {n : Nat} (params : Fin n → Shrink.{u} X) :
    Assignment ZFSet.{u} n :=
  fun i => ((equivShrink X).symm (params i)).val

def nameValue (X : ZFSet.{u}) (name : Name X) : ZFSet.{u} :=
  ZFSet.sep (fun z => name.2.1.holds (fun x y => x ∈ y) (fun x => x ∈ X)
    (extend z (nameParams X name.2.2))) X

/-- The definable power set, with local first-order semantics and parameters
from the local domain.  This is an actual set, not a class-existence premise. -/
def Def (X : ZFSet.{u}) : ZFSet.{u} := ZFSet.range (nameValue X)

theorem mem_Def_iff_formula (X Y : ZFSet.{u}) :
    Y ∈ Def X ↔ ∃ (n : Nat) (params : Assignment ZFSet.{u} n)
      (p : Formula (n + 1)),
      (∀ i, params i ∈ X) ∧
      ∀ z, z ∈ Y ↔ z ∈ X ∧
        p.holds (fun x y => x ∈ y) (fun x => x ∈ X) (extend z params) := by
  rw [Def, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨n, p, params⟩, rfl⟩
    refine ⟨n, nameParams X params, p, ?_, ?_⟩
    · intro i
      exact ((equivShrink X).symm (params i)).property
    · intro z
      exact ZFSet.mem_sep
  · rintro ⟨n, params, p, hparams, hY⟩
    refine ⟨⟨n, p, fun i => equivShrink X ⟨params i, hparams i⟩⟩, ?_⟩
    have hp : nameParams X (fun i => equivShrink X ⟨params i, hparams i⟩) =
        params := by
      funext i
      simp only [nameParams, Equiv.symm_apply_apply]
    apply ZFSet.ext
    intro z
    simpa only [nameValue, hp, ZFSet.mem_sep]
      using (hY z).symm

/-- Every set defined by a local formula with allowed parameters belongs
to the actual definable power set. -/
theorem separation_mem_Def (X : ZFSet.{u}) {n : Nat}
    (params : Assignment ZFSet.{u} n) (p : Formula (n + 1))
    (hparams : ∀ i, params i ∈ X) :
    ZFSet.sep (fun z => p.holds (fun x y => x ∈ y) (fun x => x ∈ X)
      (extend z params)) X ∈ Def X := by
  exact (mem_Def_iff_formula X _).mpr ⟨n, params, p, hparams,
    fun _ => ZFSet.mem_sep⟩

theorem mem_Def_subset {X Y : ZFSet.{u}} (hY : Y ∈ Def X) : Y ⊆ X := by
  obtain ⟨n, params, p, _, hY'⟩ := (mem_Def_iff_formula X Y).mp hY
  intro z hz
  exact ((hY' z).mp hz).1

/-- The entire domain is a definable subset of itself, including the empty
domain. The naming formula is the parameter-free tautology. -/
theorem self_mem_Def (X : ZFSet.{u}) : X ∈ Def X := by
  apply (mem_Def_iff_formula X X).mpr
  refine ⟨0, (fun i => Fin.elim0 i), .neg .falsum,
    (fun i => Fin.elim0 i), ?_⟩
  intro z
  change z ∈ X ↔ z ∈ X ∧ ¬ False
  exact ⟨fun h => ⟨h, not_false⟩, And.left⟩

/-- An element of a transitive set names itself as the subset consisting
of its members. -/
theorem subset_Def_of_transitive {X : ZFSet.{u}} (hX : X.IsTransitive) :
    X ⊆ Def X := by
  intro a ha
  apply (mem_Def_iff_formula X a).mpr
  refine ⟨1, (fun _ => a), .member 0 1, (fun _ => ha), ?_⟩
  intro z
  change z ∈ a ↔ z ∈ X ∧ z ∈ a
  exact ⟨fun hz => ⟨hX a ha hz, hz⟩, And.right⟩

theorem Def_transitive {X : ZFSet.{u}} (hX : X.IsTransitive) :
    (Def X).IsTransitive := by
  intro a ha z hz
  exact subset_Def_of_transitive hX (mem_Def_subset ha hz)

private theorem or_iff_bounded {P Q D : Prop} (hP : P → D) (hQ : Q → D) :
    P ∨ Q ↔ D ∧ ¬ (¬ P ∧ ¬ Q) := by
  classical
  constructor
  · intro h
    refine ⟨h.elim hP hQ, ?_⟩
    rintro ⟨hnP, hnQ⟩
    exact h.elim hnP hnQ
  · rintro ⟨_, hn⟩
    by_cases hP' : P
    · exact Or.inl hP'
    · exact Or.inr (Classical.byContradiction (fun hQ' => hn ⟨hP', hQ'⟩))

private theorem and_iff_bounded {P Q D : Prop} (hP : P → D) :
    P ∧ Q ↔ D ∧ (P ∧ Q) :=
  ⟨fun h => ⟨hP h.1, h⟩, And.right⟩

/-- The unordered pair has an explicit local defining formula. -/
theorem unorderedPair_mem_Def {X a b : ZFSet.{u}} (ha : a ∈ X) (hb : b ∈ X) :
    ({a, b} : ZFSet.{u}) ∈ Def X := by
  apply (mem_Def_iff_formula X _).mpr
  refine ⟨2, extend a (fun _ : Fin 1 => b),
    .neg (.conj (.neg (.equal 0 1)) (.neg (.equal 0 2))), ?_, ?_⟩
  · intro i
    exact Fin.cases ha (fun _ => hb) i
  · intro z
    change z ∈ ({a, b} : ZFSet) ↔ z ∈ X ∧ ¬ (¬ z = a ∧ ¬ z = b)
    rw [ZFSet.mem_pair]
    exact or_iff_bounded (fun h => h ▸ ha) (fun h => h ▸ hb)

theorem union_mem_Def {X a b : ZFSet.{u}} (hX : X.IsTransitive)
    (ha : a ∈ X) (hb : b ∈ X) : a ∪ b ∈ Def X := by
  apply (mem_Def_iff_formula X _).mpr
  refine ⟨2, extend a (fun _ : Fin 1 => b),
    .neg (.conj (.neg (.member 0 1)) (.neg (.member 0 2))), ?_, ?_⟩
  · intro i
    exact Fin.cases ha (fun _ => hb) i
  · intro z
    change z ∈ a ∪ b ↔ z ∈ X ∧ ¬ (¬ z ∈ a ∧ ¬ z ∈ b)
    rw [ZFSet.mem_union]
    exact or_iff_bounded (fun hz => hX a ha hz) (fun hz => hX b hb hz)

theorem inter_mem_Def {X a b : ZFSet.{u}} (hX : X.IsTransitive)
    (ha : a ∈ X) (hb : b ∈ X) : a ∩ b ∈ Def X := by
  apply (mem_Def_iff_formula X _).mpr
  refine ⟨2, extend a (fun _ : Fin 1 => b),
    .conj (.member 0 1) (.member 0 2), ?_, ?_⟩
  · intro i
    exact Fin.cases ha (fun _ => hb) i
  · intro z
    change z ∈ a ∩ b ↔ z ∈ X ∧ (z ∈ a ∧ z ∈ b)
    rw [ZFSet.mem_inter]
    exact and_iff_bounded (fun hz => hX a ha hz)

theorem diff_mem_Def {X a b : ZFSet.{u}} (hX : X.IsTransitive)
    (ha : a ∈ X) (hb : b ∈ X) : a \ b ∈ Def X := by
  apply (mem_Def_iff_formula X _).mpr
  refine ⟨2, extend a (fun _ : Fin 1 => b),
    .conj (.member 0 1) (.neg (.member 0 2)), ?_, ?_⟩
  · intro i
    exact Fin.cases ha (fun _ => hb) i
  · intro z
    change z ∈ a \ b ↔ z ∈ X ∧ (z ∈ a ∧ ¬ z ∈ b)
    rw [ZFSet.mem_sdiff]
    exact and_iff_bounded (fun hz => hX a ha hz)

theorem sUnion_mem_Def {X a : ZFSet.{u}} (hX : X.IsTransitive)
    (ha : a ∈ X) : (ZFSet.sUnion a : ZFSet) ∈ Def X := by
  apply (mem_Def_iff_formula X _).mpr
  refine ⟨1, (fun _ => a),
    .existsFirst (.conj (.member 0 2) (.member 1 0)), (fun _ => ha), ?_⟩
  intro z
  change z ∈ (ZFSet.sUnion a : ZFSet) ↔ z ∈ X ∧ ∃ y, y ∈ X ∧ (y ∈ a ∧ z ∈ y)
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    have hyX := hX a ha hy
    exact ⟨hX y hyX hz, y, hyX, hy, hz⟩
  · rintro ⟨_, y, _, hy, hz⟩
    exact ⟨y, hy, hz⟩

/-- The independent semantic constructibility recursion. -/
def L (a : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn a ∅ (fun _ X => Def X)
    (fun a _ f => ⋃₀ ZFSet.range (fun b : Iio a => f b.val b.property))

@[simp] theorem L_zero : L (0 : Ordinal.{u}) = ∅ := by
  simp only [L, Ordinal.limitRecOn_zero]

@[simp] theorem L_succ (a : Ordinal.{u}) : L (succ a) = Def (L a) := by
  simp only [L, Ordinal.limitRecOn_succ]

theorem L_limit (a : Ordinal.{u}) (ha : Order.IsSuccLimit a) :
    L a = ⋃₀ ZFSet.range (fun b : Iio a => L b.val) := by
  unfold L
  rw [Ordinal.limitRecOn_limit _ _ _ _ ha]

theorem mem_L_limit (a : Ordinal.{u}) (ha : Order.IsSuccLimit a) (x : ZFSet.{u}) :
    x ∈ L a ↔ ∃ b < a, x ∈ L b := by
  rw [L_limit a ha, ZFSet.mem_sUnion]
  simp only [ZFSet.mem_range, Set.mem_range]
  constructor
  · rintro ⟨Y, ⟨b, rfl⟩, hx⟩
    exact ⟨b.val, b.property, hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨L b, ⟨⟨b, hb⟩, rfl⟩, hx⟩

theorem L_transitive (a : Ordinal.{u}) : (L a).IsTransitive := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [L_zero] using ZFSet.isTransitive_empty
  | add_one a ih => change (L (succ a)).IsTransitive; simpa only [L_succ] using Def_transitive ih
  | limit a ha ih =>
    intro x hx y hy
    obtain ⟨b, hb, hxb⟩ := (mem_L_limit a ha x).mp hx
    exact (mem_L_limit a ha y).mpr ⟨b, hb, ih b hb x hxb hy⟩

theorem L_step_subset (a : Ordinal.{u}) : L a ⊆ L (succ a) := by
  rw [L_succ]
  exact subset_Def_of_transitive (L_transitive a)

theorem L_self_mem_succ (a : Ordinal.{u}) : L a ∈ L (succ a) := by
  rw [L_succ]
  exact self_mem_Def (L a)

theorem L_monotone : ∀ a b : Ordinal.{u}, a ≤ b → L a ⊆ L b := by
  intro a b
  induction b using Ordinal.limitRecOn generalizing a with
  | zero =>
    intro hab x hx
    have : a = 0 := le_antisymm hab (bot_le)
    simpa only [this] using hx
  | add_one b ih =>
    intro hab x hx
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact L_step_subset b (ih a (lt_succ_iff.mp hlt) hx)
    · exact hx
  | limit b hb ih =>
    intro hab x hx
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact (mem_L_limit b hb x).mpr ⟨a, hlt, hx⟩
    · exact hx

def Constructible (x : ZFSet.{u}) : Prop := ∃ a : Ordinal.{u}, x ∈ L a

theorem L_is_constructible (a : Ordinal.{u}) : Constructible (L a) :=
  ⟨succ a, L_self_mem_succ a⟩

theorem constructible_transitive :
    Hereditary.TransitiveClass (fun x y : ZFSet.{u} => x ∈ y) Constructible := by
  intro X x hX hx
  obtain ⟨a, hXa⟩ := hX
  exact ⟨a, L_transitive a X hXa hx⟩

/-- Every actual set of constructible objects is contained in an actual L
stage. This follows by taking the supremum of a small family of witnesses. -/
theorem constructible_stageBounded (A : ZFSet.{u})
    (hA : ∀ x, x ∈ A → Constructible x) :
    ∃ a : Ordinal.{u}, A ⊆ L a := by
  classical
  have witnesses : ∀ x : A, ∃ a : Ordinal.{u}, x.val ∈ L a :=
    fun x => hA x.val x.property
  choose f hf using witnesses
  refine ⟨iSup f, ?_⟩
  intro x hx
  exact L_monotone (f ⟨x, hx⟩) (iSup f) (Ordinal.le_iSup f ⟨x, hx⟩)
    (hf ⟨x, hx⟩)

theorem constructible_almostUniversal (A : ZFSet.{u})
    (hA : ∀ x, x ∈ A → Constructible x) :
    ∃ B : ZFSet.{u}, Constructible B ∧ A ⊆ B := by
  obtain ⟨a, ha⟩ := constructible_stageBounded A hA
  exact ⟨L a, L_is_constructible a, ha⟩

theorem constructible_common_stage {a b : ZFSet.{u}}
    (ha : Constructible a) (hb : Constructible b) :
    ∃ c : Ordinal.{u}, a ∈ L c ∧ b ∈ L c := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact ⟨max i j, L_monotone i (max i j) (le_max_left i j) hi,
    L_monotone j (max i j) (le_max_right i j) hj⟩

theorem empty_constructible : Constructible (∅ : ZFSet.{u}) := by
  simpa only [L_zero] using L_is_constructible (0 : Ordinal.{u})

theorem constructible_unorderedPair {a b : ZFSet.{u}}
    (ha : Constructible a) (hb : Constructible b) :
    Constructible ({a, b} : ZFSet.{u}) := by
  obtain ⟨c, hac, hbc⟩ := constructible_common_stage ha hb
  refine ⟨succ c, ?_⟩
  rw [L_succ]
  exact unorderedPair_mem_Def hac hbc

theorem constructible_singleton {a : ZFSet.{u}} (ha : Constructible a) :
    Constructible ({a} : ZFSet.{u}) := by
  simpa only [ZFSet.pair_eq_singleton] using constructible_unorderedPair ha ha

/-- Closure under the actual Kuratowski point-pair coding, independently
of the QR coding used by the operational hierarchy. -/
theorem constructible_pair {a b : ZFSet.{u}}
    (ha : Constructible a) (hb : Constructible b) : Constructible (ZFSet.pair a b) :=
  constructible_unorderedPair (constructible_singleton ha)
    (constructible_unorderedPair ha hb)

theorem constructible_union {a b : ZFSet.{u}}
    (ha : Constructible a) (hb : Constructible b) : Constructible (a ∪ b) := by
  obtain ⟨c, hac, hbc⟩ := constructible_common_stage ha hb
  refine ⟨succ c, ?_⟩
  rw [L_succ]
  exact union_mem_Def (L_transitive c) hac hbc

theorem constructible_inter {a b : ZFSet.{u}}
    (ha : Constructible a) (hb : Constructible b) : Constructible (a ∩ b) := by
  obtain ⟨c, hac, hbc⟩ := constructible_common_stage ha hb
  refine ⟨succ c, ?_⟩
  rw [L_succ]
  exact inter_mem_Def (L_transitive c) hac hbc

theorem constructible_diff {a b : ZFSet.{u}}
    (ha : Constructible a) (hb : Constructible b) : Constructible (a \ b) := by
  obtain ⟨c, hac, hbc⟩ := constructible_common_stage ha hb
  refine ⟨succ c, ?_⟩
  rw [L_succ]
  exact diff_mem_Def (L_transitive c) hac hbc

theorem constructible_sUnion {a : ZFSet.{u}} (ha : Constructible a) :
    Constructible (ZFSet.sUnion a : ZFSet) := by
  obtain ⟨c, hac⟩ := ha
  refine ⟨succ c, ?_⟩
  rw [L_succ]
  exact sUnion_mem_Def (L_transitive c) hac

end OperationalUniverses.ConcreteZF.Constructibility
