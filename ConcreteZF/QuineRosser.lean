import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Logic.Function.Basic
import OperationalUniverses.QuineRosser

/-!
# Concrete Quine--Rosser ordered pairs in mathlib's ZFSet universe

The finite von Neumann ordinals are defined recursively.  A point shift sends
each finite ordinal to its successor and fixes every other set.  The first
tag is the pointwise image under this shift; the second additionally inserts
the empty set.  Tagged images of the members of two sets form their QR pair.

All coding identities below are proved for actual `ZFSet` objects.  The local
`Classical.allZFSetDefinable` instance is mathlib's quotient-lift representability
instance, not a claim of first-order definability or ordinal definability.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.QR

universe u

attribute [local instance] Classical.allZFSetDefinable

def natSet : Nat → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (natSet n) (natSet n)

def Finite (x : ZFSet.{u}) : Prop := ∃ n, x = natSet n

theorem finite_empty : Finite (∅ : ZFSet.{u}) := ⟨0, rfl⟩

theorem finite_succ {x : ZFSet.{u}} (hx : Finite x) : Finite (insert x x) := by
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n + 1, rfl⟩

theorem mem_natSet_finite (n : Nat) {x : ZFSet.{u}}
    (hx : x ∈ natSet n) : Finite x := by
  induction n with
  | zero => exact False.elim (ZFSet.notMem_empty x hx)
  | succ n ih =>
    rcases ZFSet.mem_insert_iff.mp hx with h | h
    · exact ⟨n, h⟩
    · exact ih h

theorem finite_transitive :
    Hereditary.TransitiveClass (fun x y : ZFSet.{u} => x ∈ y) Finite := by
  rintro x y ⟨n, rfl⟩ hy
  exact mem_natSet_finite n hy

theorem natSet_eq_mk_ofNat (n : Nat) : natSet.{u} n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change insert (natSet n) (natSet n) =
      insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n))
    rw [ih]

theorem natSet_mem_omega (n : Nat) : natSet.{u} n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

/-- The concrete predicate is precisely membership in the standard von
Neumann omega, not an arbitrary designated collection of finite objects. -/
theorem finite_iff_mem_omega (x : ZFSet.{u}) : Finite x ↔ x ∈ ZFSet.omega := by
  constructor
  · rintro ⟨n, rfl⟩
    exact natSet_mem_omega n
  · refine Quotient.inductionOn x ?_
    intro p hp
    obtain ⟨⟨n⟩, hn⟩ := hp
    exact ⟨n, (ZFSet.sound hn).trans (natSet_eq_mk_ofNat n).symm⟩

theorem successor_ne_empty (x : ZFSet.{u}) : insert x x ≠ (∅ : ZFSet) := by
  intro h
  have hx := ZFSet.mem_insert x x
  rw [h] at hx
  exact ZFSet.notMem_empty x hx

theorem successor_injective : Function.Injective (fun x : ZFSet.{u} => insert x x) := by
  intro a b h
  change insert a a = insert b b at h
  have ha : a ∈ insert b b := by
    rw [← h]
    exact ZFSet.mem_insert a a
  have hb : b ∈ insert a a := by
    rw [h]
    exact ZFSet.mem_insert b b
  rcases ZFSet.mem_insert_iff.mp ha with hab | hab
  · exact hab
  · rcases ZFSet.mem_insert_iff.mp hb with hba | hba
    · exact hba.symm
    · exact False.elim (ZFSet.mem_asymm hab hba)

def shift (x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if Finite x then insert x x else x

theorem shift_of_finite {x : ZFSet.{u}} (hx : Finite x) : shift x = insert x x := by
  simp [shift, hx]

theorem shift_of_nonfinite {x : ZFSet.{u}} (hx : ¬ Finite x) : shift x = x := by
  simp [shift, hx]

theorem shift_finite {x : ZFSet.{u}} (hx : Finite x) : Finite (shift x) := by
  rw [shift_of_finite hx]
  exact finite_succ hx

theorem shift_ne_empty (x : ZFSet.{u}) : shift x ≠ (∅ : ZFSet) := by
  classical
  by_cases h : Finite x
  · rw [shift_of_finite h]
    exact successor_ne_empty x
  · rw [shift_of_nonfinite h]
    intro hx
    exact h (hx.symm ▸ finite_empty)

theorem shift_injective : Function.Injective (shift : ZFSet.{u} → ZFSet.{u}) := by
  classical
  intro a b hab
  by_cases ha : Finite a
  · by_cases hb : Finite b
    · rw [shift_of_finite ha, shift_of_finite hb] at hab
      exact successor_injective hab
    · have hfb : Finite b := by
        rw [← shift_of_nonfinite hb, ← hab]
        exact shift_finite ha
      exact False.elim (hb hfb)
  · by_cases hb : Finite b
    · have hfa : Finite a := by
        rw [← shift_of_nonfinite ha, hab]
        exact shift_finite hb
      exact False.elim (ha hfa)
    · simpa only [shift_of_nonfinite ha, shift_of_nonfinite hb] using hab

theorem shift_surjective_nonempty {z : ZFSet.{u}} (hz : z ≠ ∅) :
    ∃ x, shift x = z := by
  classical
  by_cases hf : Finite z
  · obtain ⟨n, rfl⟩ := hf
    cases n with
    | zero => exact False.elim (hz rfl)
    | succ n =>
      exact ⟨natSet n, shift_of_finite ⟨n, rfl⟩⟩
  · exact ⟨z, shift_of_nonfinite hf⟩

def unshift : ZFSet.{u} → ZFSet.{u} := Function.invFun shift

theorem unshift_shift (x : ZFSet.{u}) : unshift (shift x) = x :=
  Function.leftInverse_invFun shift_injective x

theorem shift_unshift {x : ZFSet.{u}} (hx : x ≠ ∅) : shift (unshift x) = x :=
  Function.invFun_eq (shift_surjective_nonempty hx)

def tag0 (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.image shift x

def tag1 (x : ZFSet.{u}) : ZFSet.{u} := insert ∅ (tag0 x)

def untag (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.image unshift (ZFSet.sep (fun z => z ≠ ∅) x)

theorem empty_not_mem_tag0 (x : ZFSet.{u}) : (∅ : ZFSet) ∉ tag0 x := by
  rintro h
  obtain ⟨y, _, hy⟩ := ZFSet.mem_image.mp h
  exact shift_ne_empty y hy

theorem empty_mem_tag1 (x : ZFSet.{u}) : (∅ : ZFSet) ∈ tag1 x :=
  ZFSet.mem_insert _ _

theorem untag_tag0 (x : ZFSet.{u}) : untag (tag0 x) = x := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨t, ht, htz⟩ := ZFSet.mem_image.mp hz
    obtain ⟨y, hy, hyt⟩ := ZFSet.mem_image.mp (ZFSet.mem_sep.mp ht).1
    have hyz : y = z := by
      rw [← hyt, unshift_shift] at htz
      exact htz
    exact hyz ▸ hy
  · intro hz
    apply ZFSet.mem_image.mpr
    exact ⟨shift z, ZFSet.mem_sep.mpr
      ⟨ZFSet.mem_image.mpr ⟨z, hz, rfl⟩, shift_ne_empty z⟩, unshift_shift z⟩

theorem untag_tag1 (x : ZFSet.{u}) : untag (tag1 x) = x := by
  have hsep : ZFSet.sep (fun z => z ≠ (∅ : ZFSet)) (tag1 x) =
      ZFSet.sep (fun z => z ≠ (∅ : ZFSet)) (tag0 x) := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep, tag1, ZFSet.mem_insert_iff]
    constructor
    · rintro ⟨hz0 | hz, hne⟩
      · exact False.elim (hne hz0)
      · exact ⟨hz, hne⟩
    · rintro ⟨hz, hne⟩
      exact ⟨Or.inr hz, hne⟩
  unfold untag
  rw [hsep]
  exact untag_tag0 x

theorem tag0_untag {x : ZFSet.{u}} (hx : (∅ : ZFSet) ∉ x) : tag0 (untag x) = x := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, hyz⟩ := ZFSet.mem_image.mp hz
    obtain ⟨t, ht, hty⟩ := ZFSet.mem_image.mp hy
    obtain ⟨htx, htne⟩ := ZFSet.mem_sep.mp ht
    have htz : t = z := by
      rw [← hty, shift_unshift htne] at hyz
      exact hyz
    exact htz ▸ htx
  · intro hz
    have hzNe : z ≠ (∅ : ZFSet) := fun h => hx (h ▸ hz)
    apply ZFSet.mem_image.mpr
    exact ⟨unshift z, ZFSet.mem_image.mpr
      ⟨z, ZFSet.mem_sep.mpr ⟨hz, hzNe⟩, rfl⟩, shift_unshift hzNe⟩

theorem tag1_untag {x : ZFSet.{u}} (hx : (∅ : ZFSet) ∈ x) : tag1 (untag x) = x := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    rcases ZFSet.mem_insert_iff.mp hz with hz0 | hz
    · exact hz0.symm ▸ hx
    · obtain ⟨y, hy, hyz⟩ := ZFSet.mem_image.mp hz
      obtain ⟨t, ht, hty⟩ := ZFSet.mem_image.mp hy
      obtain ⟨htx, htne⟩ := ZFSet.mem_sep.mp ht
      have htz : t = z := by
        rw [← hty, shift_unshift htne] at hyz
        exact hyz
      exact htz ▸ htx
  · intro hz
    classical
    by_cases h : z = (∅ : ZFSet)
    · exact ZFSet.mem_insert_iff.mpr (Or.inl h)
    · apply ZFSet.mem_insert_iff.mpr
      apply Or.inr
      apply ZFSet.mem_image.mpr
      exact ⟨unshift z, ZFSet.mem_image.mpr
        ⟨z, ZFSet.mem_sep.mpr ⟨hz, h⟩, rfl⟩, shift_unshift h⟩

theorem tag0_nonfinite (x z : ZFSet.{u}) (hz : ¬ Finite z) :
    z ∈ tag0 x ↔ z ∈ x := by
  constructor
  · intro h
    obtain ⟨y, hy, hyz⟩ := ZFSet.mem_image.mp h
    have hyn : ¬ Finite y := by
      intro hf
      exact hz (hyz ▸ shift_finite hf)
    rw [shift_of_nonfinite hyn] at hyz
    exact hyz ▸ hy
  · intro h
    exact ZFSet.mem_image.mpr ⟨z, h, shift_of_nonfinite hz⟩

theorem tag1_nonfinite (x z : ZFSet.{u}) (hz : ¬ Finite z) :
    z ∈ tag1 x ↔ z ∈ x := by
  have hz0 : z ≠ (∅ : ZFSet) := fun h => hz (h.symm ▸ finite_empty)
  simp only [tag1, ZFSet.mem_insert_iff, hz0, false_or, tag0_nonfinite x z hz]

def pair (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.image tag0 a ∪ ZFSet.image tag1 b

def fst (z : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.image untag (ZFSet.sep (fun t => (∅ : ZFSet) ∉ t) z)

def snd (z : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.image untag (ZFSet.sep (fun t => (∅ : ZFSet) ∈ t) z)

theorem mem_pair (a b z : ZFSet.{u}) : z ∈ pair a b ↔
    (∃ x, x ∈ a ∧ z = tag0 x) ∨ (∃ y, y ∈ b ∧ z = tag1 y) := by
  simp only [pair, ZFSet.mem_union, ZFSet.mem_image, eq_comm]

theorem fst_pair (a b : ZFSet.{u}) : fst (pair a b) = a := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨t, ht, htz⟩ := ZFSet.mem_image.mp hz
    obtain ⟨htp, ht0⟩ := ZFSet.mem_sep.mp ht
    rcases (mem_pair a b t).mp htp with ⟨x, hx, rfl⟩ | ⟨y, _, rfl⟩
    · rw [untag_tag0] at htz
      exact htz ▸ hx
    · exact False.elim (ht0 (empty_mem_tag1 y))
  · intro hz
    exact ZFSet.mem_image.mpr ⟨tag0 z, ZFSet.mem_sep.mpr
      ⟨(mem_pair a b (tag0 z)).mpr (Or.inl ⟨z, hz, rfl⟩), empty_not_mem_tag0 z⟩,
      untag_tag0 z⟩

theorem snd_pair (a b : ZFSet.{u}) : snd (pair a b) = b := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨t, ht, htz⟩ := ZFSet.mem_image.mp hz
    obtain ⟨htp, ht0⟩ := ZFSet.mem_sep.mp ht
    rcases (mem_pair a b t).mp htp with ⟨x, _, rfl⟩ | ⟨y, hy, rfl⟩
    · exact False.elim (empty_not_mem_tag0 x ht0)
    · rw [untag_tag1] at htz
      exact htz ▸ hy
  · intro hz
    exact ZFSet.mem_image.mpr ⟨tag1 z, ZFSet.mem_sep.mpr
      ⟨(mem_pair a b (tag1 z)).mpr (Or.inr ⟨z, hz, rfl⟩), empty_mem_tag1 z⟩,
      untag_tag1 z⟩

theorem pair_fst_snd (z : ZFSet.{u}) : pair (fst z) (snd z) = z := by
  apply ZFSet.ext
  intro t
  constructor
  · intro ht
    rcases (mem_pair (fst z) (snd z) t).mp ht with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨w, hw, hwx⟩ := ZFSet.mem_image.mp hx
      obtain ⟨hwz, hw0⟩ := ZFSet.mem_sep.mp hw
      rw [← hwx, tag0_untag hw0]
      exact hwz
    · obtain ⟨w, hw, hwy⟩ := ZFSet.mem_image.mp hy
      obtain ⟨hwz, hw0⟩ := ZFSet.mem_sep.mp hw
      rw [← hwy, tag1_untag hw0]
      exact hwz
  · intro ht
    classical
    by_cases h0 : (∅ : ZFSet) ∈ t
    · exact (mem_pair (fst z) (snd z) t).mpr (Or.inr
        ⟨untag t, ZFSet.mem_image.mpr ⟨t, ZFSet.mem_sep.mpr ⟨ht, h0⟩, rfl⟩,
        (tag1_untag h0).symm⟩)
    · exact (mem_pair (fst z) (snd z) t).mpr (Or.inl
        ⟨untag t, ZFSet.mem_image.mpr ⟨t, ZFSet.mem_sep.mpr ⟨ht, h0⟩, rfl⟩,
        (tag0_untag h0).symm⟩)

theorem pair_injective {a b c d : ZFSet.{u}} (h : pair a b = pair c d) :
    a = c ∧ b = d := by
  constructor
  · have hf := congrArg fst h
    simpa only [fst_pair] using hf
  · have hs := congrArg snd h
    simpa only [snd_pair] using hs

/-- A concrete instance of every QR coding law used by the original
hereditary and hierarchy transitivity proofs. -/
def coding : OperationalUniverses.QuineRosser.Coding ZFSet.{u} where
  mem := fun x y => x ∈ y
  empty := ∅
  singleton := fun x => {x}
  union := ZFSet.sUnion
  pair := pair
  fst := fst
  snd := snd
  finite := Finite
  tag0 := tag0
  tag1 := tag1
  ext := fun _ _ h => ZFSet.ext h
  not_mem_empty := ZFSet.notMem_empty
  mem_singleton := fun _ _ => ZFSet.mem_singleton
  mem_union := fun _ _ => ZFSet.mem_sUnion
  finite_transitive := finite_transitive
  tag0_nonfinite := tag0_nonfinite
  tag1_nonfinite := tag1_nonfinite
  mem_pair := mem_pair
  fst_pair := fst_pair
  snd_pair := snd_pair
  pair_fst_snd := pair_fst_snd

end OperationalUniverses.ConcreteZF.QR
