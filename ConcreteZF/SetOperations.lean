import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Tactic.Tauto
import OperationalUniverses.StageClosure
import OperationalUniverses.BinaryODBridge
import OperationalUniverses.GodelBasis

/-!
# Concrete relational operations on mathlib's ZFSet

Only the ordered-pair coding is a parameter here.  All sets, membership,
unions, products, relational operations and their membership laws are actual
ZFSet definitions.  The parameter is a bijective coding of ordered pairs;
the concrete Quine--Rosser construction supplies it separately.

The local `allZFSetDefinable` instance permits quotient-level set images.
It is NOT first-order definability and is never used as an OD soundness proof.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF

universe u

attribute [local instance] Classical.allZFSetDefinable

structure PairCoding where
  pair : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  fst : ZFSet.{u} → ZFSet.{u}
  snd : ZFSet.{u} → ZFSet.{u}
  fst_pair : ∀ a b, fst (pair a b) = a
  snd_pair : ∀ a b, snd (pair a b) = b
  pair_fst_snd : ∀ z, pair (fst z) (snd z) = z

namespace PairCoding

variable (c : PairCoding.{u})

theorem injective {a b d e : ZFSet.{u}} (h : c.pair a b = c.pair d e) :
    a = d ∧ b = e := by
  have h₁ := congrArg c.fst h
  have h₂ := congrArg c.snd h
  simpa only [c.fst_pair, c.snd_pair] using And.intro h₁ h₂

@[simp] theorem pair_inj {a b d e : ZFSet.{u}} :
    c.pair a b = c.pair d e ↔ a = d ∧ b = e :=
  ⟨c.injective, by rintro ⟨rfl, rfl⟩; rfl⟩

def product (A B : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun p : A × B => c.pair p.1.val p.2.val)

theorem mem_product (z A B : ZFSet.{u}) :
    z ∈ c.product A B ↔ ∃ a b, a ∈ A ∧ b ∈ B ∧ z = c.pair a b := by
  rw [product, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    exact ⟨a, b, ha, hb, h.symm⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h.symm⟩

@[simp] theorem pair_mem_product (a b A B : ZFSet.{u}) :
    c.pair a b ∈ c.product A B ↔ a ∈ A ∧ b ∈ B := by
  rw [mem_product]
  constructor
  · rintro ⟨d, e, hd, he, h⟩
    obtain ⟨rfl, rfl⟩ := c.injective h
    exact ⟨hd, he⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, b, ha, hb, rfl⟩

def domain (R : ZFSet.{u}) : ZFSet.{u} := ZFSet.image c.fst R

theorem mem_domain (a R : ZFSet.{u}) :
    a ∈ c.domain R ↔ ∃ b, c.pair a b ∈ R := by
  rw [domain, ZFSet.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨c.snd t, by simpa only [c.pair_fst_snd] using ht⟩
  · rintro ⟨b, hb⟩
    exact ⟨c.pair a b, hb, c.fst_pair a b⟩

def converse (R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.image (fun t => c.pair (c.snd t) (c.fst t)) R

theorem mem_converse (z R : ZFSet.{u}) :
    z ∈ c.converse R ↔ ∃ a b, c.pair a b ∈ R ∧ z = c.pair b a := by
  rw [converse, ZFSet.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨c.fst t, c.snd t, by simpa only [c.pair_fst_snd] using ht, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨c.pair a b, hab, by rw [c.fst_pair, c.snd_pair]⟩

@[simp] theorem pair_mem_converse (a b R : ZFSet.{u}) :
    c.pair a b ∈ c.converse R ↔ c.pair b a ∈ R := by
  rw [mem_converse]
  constructor
  · rintro ⟨d, e, hde, h⟩
    obtain ⟨rfl, rfl⟩ := c.injective h
    exact hde
  · intro h
    exact ⟨b, a, h, rfl⟩

def compose (R S : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun p : {p : R × S // c.snd p.1.val = c.fst p.2.val} =>
    c.pair (c.fst p.val.1.val) (c.snd p.val.2.val))

theorem mem_compose (z R S : ZFSet.{u}) :
    z ∈ c.compose R S ↔ ∃ a b d,
      c.pair a b ∈ R ∧ c.pair b d ∈ S ∧ z = c.pair a d := by
  rw [compose, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨r, hr⟩, ⟨s, hs⟩⟩, hrs⟩, h⟩
    refine ⟨c.fst r, c.snd r, c.snd s, ?_, ?_, h.symm⟩
    · simpa only [c.pair_fst_snd] using hr
    · change c.snd r = c.fst s at hrs
      rw [hrs, c.pair_fst_snd]
      exact hs
  · rintro ⟨a, b, d, hab, hbd, h⟩
    refine ⟨⟨⟨⟨c.pair a b, hab⟩, ⟨c.pair b d, hbd⟩⟩, ?_⟩, ?_⟩
    · simp only [c.fst_pair, c.snd_pair]
    · simpa only [c.fst_pair, c.snd_pair] using h.symm

theorem pair_mem_compose (a d R S : ZFSet.{u}) :
    c.pair a d ∈ c.compose R S ↔ ∃ b, c.pair a b ∈ R ∧ c.pair b d ∈ S := by
  rw [mem_compose]
  constructor
  · rintro ⟨x, b, y, hxb, hby, heq⟩
    obtain ⟨rfl, rfl⟩ := c.injective heq
    exact ⟨b, hxb, hby⟩
  · rintro ⟨b, hab, hbd⟩
    exact ⟨a, b, d, hab, hbd, rfl⟩

def diag (X : ZFSet.{u}) : ZFSet.{u} := ZFSet.image (fun a => c.pair a a) X
def membershipRel (X : ZFSet.{u}) : ZFSet.{u} :=
  (c.product X X).sep (fun p => c.fst p ∈ c.snd p)
def intersectionRel (X : ZFSet.{u}) : ZFSet.{u} :=
  (c.product X X).sep (fun p => ∃ z, z ∈ c.fst p ∧ z ∈ c.snd p)
def proj1 (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.image (fun p => c.pair p (c.fst p)) (c.product X X)
def proj2 (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.image (fun p => c.pair p (c.snd p)) (c.product X X)
def singletonLift (R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.image (fun p => c.pair {c.fst p} {c.snd p}) R

theorem mem_diag (z X : ZFSet.{u}) :
    z ∈ c.diag X ↔ ∃ a, a ∈ X ∧ z = c.pair a a := by
  simp only [diag, ZFSet.mem_image, eq_comm]

theorem pair_mem_membershipRel (a b X : ZFSet.{u}) :
    c.pair a b ∈ c.membershipRel X ↔ a ∈ X ∧ b ∈ X ∧ a ∈ b := by
  simp only [membershipRel, ZFSet.mem_sep, pair_mem_product, c.fst_pair, c.snd_pair]
  tauto

theorem mem_proj1 (z X : ZFSet.{u}) :
    z ∈ c.proj1 X ↔ ∃ a b, a ∈ X ∧ b ∈ X ∧ z = c.pair (c.pair a b) a := by
  rw [proj1, ZFSet.mem_image]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (c.mem_product p X X).mp hp
    exact ⟨a, b, ha, hb, by simpa only [c.fst_pair] using h.symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨c.pair a b, (c.pair_mem_product a b X X).mpr ⟨ha, hb⟩,
      by rw [c.fst_pair]⟩

theorem mem_proj2 (z X : ZFSet.{u}) :
    z ∈ c.proj2 X ↔ ∃ a b, a ∈ X ∧ b ∈ X ∧ z = c.pair (c.pair a b) b := by
  rw [proj2, ZFSet.mem_image]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (c.mem_product p X X).mp hp
    exact ⟨a, b, ha, hb, by simpa only [c.snd_pair] using h.symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨c.pair a b, (c.pair_mem_product a b X X).mpr ⟨ha, hb⟩,
      by rw [c.snd_pair]⟩

theorem pair_mem_proj1 (t a X : ZFSet.{u}) :
    c.pair t a ∈ c.proj1 X ↔ ∃ b, a ∈ X ∧ b ∈ X ∧ t = c.pair a b := by
  rw [mem_proj1]
  constructor
  · rintro ⟨x, b, hx, hb, h⟩
    obtain ⟨ht, rfl⟩ := c.injective h
    exact ⟨b, hx, hb, ht⟩
  · rintro ⟨b, ha, hb, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩

theorem pair_mem_proj2 (t b X : ZFSet.{u}) :
    c.pair t b ∈ c.proj2 X ↔ ∃ a, a ∈ X ∧ b ∈ X ∧ t = c.pair a b := by
  rw [mem_proj2]
  constructor
  · rintro ⟨a, y, ha, hy, h⟩
    obtain ⟨ht, rfl⟩ := c.injective h
    exact ⟨a, ha, hy, ht⟩
  · rintro ⟨a, ha, hb, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩

theorem domain_diag (X : ZFSet.{u}) : c.domain (c.diag X) = X := by
  apply ZFSet.ext
  intro a
  rw [mem_domain]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨d, hd, h⟩ := (c.mem_diag (c.pair a b) X).mp hb
    exact (c.injective h).1 ▸ hd
  · intro ha
    exact ⟨a, (c.mem_diag (c.pair a a) X).mpr ⟨a, ha, rfl⟩⟩

theorem product_singletons (a b : ZFSet.{u}) :
    c.product {a} {b} = {c.pair a b} := by
  apply ZFSet.ext
  intro z
  simp only [mem_product, ZFSet.mem_singleton]
  constructor
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact h
  · intro h
    exact ⟨a, b, rfl, rfl, h⟩

def ops : StageClosure.SetOps ZFSet.{u} where
  mem := fun x y => x ∈ y
  empty := ∅
  singleton := fun x => {x}
  unionSet := ZFSet.sUnion
  binaryUnion := (· ∪ ·)
  intersection := (· ∩ ·)
  difference := (· \ ·)
  product := c.product
  domain := c.domain
  converse := c.converse
  compose := c.compose
  diag := c.diag
  membershipRel := c.membershipRel
  intersectionRel := c.intersectionRel
  proj1 := c.proj1
  proj2 := c.proj2
  singletonLift := c.singletonLift
  pairRelation := fun _ => True
  pair := c.pair
  union_singleton := fun _ => ZFSet.sUnion_singleton
  domain_diag := c.domain_diag
  prod_singletons := c.product_singletons

theorem supportLaws : HierarchyTransitivity.SupportLaws c.ops where
  empty_support := fun h => ZFSet.notMem_empty _ h
  singleton_support := ZFSet.mem_singleton.mp
  unionSet_support := ZFSet.mem_sUnion.mp
  binaryUnion_support := ZFSet.mem_union.mp
  intersection_support := fun h => (ZFSet.mem_inter.mp h).1
  difference_support := fun h => (ZFSet.mem_sdiff.mp h).1
  product_support := (c.mem_product _ _ _).mp
  domain_mem := c.mem_domain _ _
  converse_support := (c.mem_converse _ _).mp
  compose_support := (c.mem_compose _ _ _).mp
  diag_support := (c.mem_diag _ _).mp
  membershipRel_support := by
    intro z X h
    change z ∈ (c.product X X).sep (fun p => c.fst p ∈ c.snd p) at h
    exact (c.mem_product z X X).mp (ZFSet.mem_sep.mp h).1
  intersectionRel_support := by
    intro z X h
    change z ∈ (c.product X X).sep (fun p => ∃ w, w ∈ c.fst p ∧ w ∈ c.snd p) at h
    exact (c.mem_product z X X).mp (ZFSet.mem_sep.mp h).1
  proj1_support := (c.mem_proj1 _ _).mp
  proj2_support := (c.mem_proj2 _ _).mp

theorem exactLaws : GodelBasis.ExactLaws c.ops where
  binaryUnion_mem := fun _ _ _ => ZFSet.mem_union
  intersection_mem := fun _ _ _ => ZFSet.mem_inter
  difference_mem := fun _ _ _ => ZFSet.mem_sdiff
  product_mem := c.mem_product
  membershipRel_mem := c.pair_mem_membershipRel
  proj1_mem := c.pair_mem_proj1
  proj2_mem := c.pair_mem_proj2
  compose_mem := c.pair_mem_compose

theorem faithfulSemantics : BinaryODBridge.FaithfulSetSemantics c.ops where
  extensionality := by
    intro a b h
    apply ZFSet.ext
    intro z
    exact iff_of_eq (congrFun h z)
  pair_injective := c.injective
  singleton_elements := by
    intro a
    funext z
    exact propext ZFSet.mem_singleton
  intersection_elements := by
    intro a b
    funext z
    exact propext ZFSet.mem_inter
  difference_elements := by
    intro a b
    funext z
    exact propext ZFSet.mem_sdiff
  product_elements := by
    intro A B
    funext z
    apply propext
    change z ∈ c.product A B ↔ ∃ a b, (a ∈ A ∧ b ∈ B) ∧ z = c.pair a b
    rw [mem_product]
    aesop
  domain_elements := by
    intro R
    funext a
    exact propext (c.mem_domain a R)
  converse_elements := by
    intro R
    funext z
    apply propext
    change z ∈ c.converse R ↔ ∃ a b, c.pair b a ∈ R ∧ z = c.pair a b
    rw [mem_converse]
    aesop
  compose_elements := by
    intro R S
    funext z
    apply propext
    change z ∈ c.compose R S ↔ ∃ a d,
      (∃ b, c.pair a b ∈ R ∧ c.pair b d ∈ S) ∧ z = c.pair a d
    rw [mem_compose]
    aesop
  proj1_elements := by
    intro X
    funext z
    apply propext
    change z ∈ c.proj1 X ↔ ∃ t a,
      (∃ b, a ∈ X ∧ b ∈ X ∧ t = c.pair a b) ∧ z = c.pair t a
    rw [mem_proj1]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨c.pair a b, a, ⟨b, ha, hb, rfl⟩, rfl⟩
    · rintro ⟨t, a, ⟨b, ha, hb, rfl⟩, hz⟩
      exact ⟨a, b, ha, hb, hz⟩
  proj2_elements := by
    intro X
    funext z
    apply propext
    change z ∈ c.proj2 X ↔ ∃ t b,
      (∃ a, a ∈ X ∧ b ∈ X ∧ t = c.pair a b) ∧ z = c.pair t b
    rw [mem_proj2]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨c.pair a b, b, ⟨a, ha, hb, rfl⟩, rfl⟩
    · rintro ⟨t, b, ⟨a, ha, hb, rfl⟩, hz⟩
      exact ⟨a, b, ha, hb, hz⟩
  membershipRel_elements := by
    intro X
    funext z
    apply propext
    change z ∈ c.membershipRel X ↔ ∃ a b,
      (a ∈ X ∧ b ∈ X ∧ a ∈ b) ∧ z = c.pair a b
    constructor
    · intro hz
      obtain ⟨a, b, ha, hb, rfl⟩ := (c.supportLaws.membershipRel_support hz)
      exact ⟨a, b, (c.pair_mem_membershipRel a b X).mp hz, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact (c.pair_mem_membershipRel a b X).mpr hab

end PairCoding
end OperationalUniverses.ConcreteZF
