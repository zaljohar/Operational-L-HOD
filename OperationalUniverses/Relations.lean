import Std

/-!
# Finite relational coordinate permutations

This file proves the two ternary-coordinate permutations used in the
relational-power construction.  It uses only Lean's standard library.

`pair` is any injective coding of ordered pairs.  No assumption that the
ambient predicate `X` is closed under pairing is made.  Composition is in
the left-to-right convention used in the question.

These are algebraic theorems, not assertions about constructibility, a
particular Quine--Rosser implementation, or Jensen's hierarchy.
-/

namespace OperationalUniverses.Relational

universe u

abbrev Pred (U : Type u) := U → Prop
abbrev Rel (U : Type u) := U → U → Prop

def converse {U : Type u} (r : Rel U) : Rel U := fun x y => r y x

/-- Left-to-right composition: first `r`, then `s`. -/
def comp {U : Type u} (r s : Rel U) : Rel U :=
  fun x z => ∃ y, r x y ∧ s y z

def inter {U : Type u} (r s : Rel U) : Rel U :=
  fun x y => r x y ∧ s x y

def domain {U : Type u} (r : Rel U) : Pred U := fun x => ∃ y, r x y

def restrictDomain {U : Type u} (s : Pred U) (r : Rel U) : Rel U :=
  fun x y => s x ∧ r x y

def PairInjective {U : Type u} (pair : U → U → U) : Prop :=
  ∀ {a b c d}, pair a b = pair c d → a = c ∧ b = d

/-- The original projection: both coordinates of its input belong to `X`. -/
def fstProj {U : Type u} (pair : U → U → U) (X : Pred U) : Rel U :=
  fun t a => ∃ b, X a ∧ X b ∧ t = pair a b

def sndProj {U : Type u} (pair : U → U → U) (X : Pred U) : Rel U :=
  fun t b => ∃ a, X a ∧ X b ∧ t = pair a b

/-- A ternary relation is represented as a binary relation from pair codes
to third coordinates. -/
def Supported {U : Type u} (pair : U → U → U) (X : Pred U)
    (S : Rel U) : Prop :=
  ∀ {t c}, S t c → ∃ a b, X a ∧ X b ∧ X c ∧ t = pair a b

def link23 {U : Type u} (pair : U → U → U) (X : Pred U)
    (S : Rel U) : Rel U :=
  inter (comp (fstProj pair X) (converse (fstProj pair X)))
    (comp S (converse (sndProj pair X)))

/-- The corrected formula, using only the original restricted projections. -/
def swap23 {U : Type u} (pair : U → U → U) (X : Pred U)
    (S : Rel U) : Rel U :=
  comp (converse (link23 pair X S)) (sndProj pair X)

def target23 {U : Type u} (pair : U → U → U) (S : Rel U) : Rel U :=
  fun t b => ∃ a c, t = pair a c ∧ S (pair a b) c

def link12 {U : Type u} (pair : U → U → U) (X : Pred U) : Rel U :=
  inter (comp (fstProj pair X) (converse (sndProj pair X)))
    (comp (sndProj pair X) (converse (fstProj pair X)))

def swap12 {U : Type u} (pair : U → U → U) (X : Pred U)
    (S : Rel U) : Rel U :=
  comp (converse (link12 pair X)) S

def target12 {U : Type u} (pair : U → U → U) (S : Rel U) : Rel U :=
  fun t c => ∃ a b, t = pair b a ∧ S (pair a b) c

section Proofs

variable {U : Type u} {pair : U → U → U} {X : Pred U}
variable (hinj : PairInjective pair)
include hinj

theorem fstProj_pair_iff {a b c : U} :
    fstProj pair X (pair a b) c ↔ X a ∧ X b ∧ c = a := by
  constructor
  · rintro ⟨d, hc, hd, heq⟩
    obtain ⟨h₁, h₂⟩ := hinj heq
    cases h₁
    cases h₂
    exact ⟨hc, hd, rfl⟩
  · rintro ⟨ha, hb, rfl⟩
    exact ⟨b, ha, hb, rfl⟩

theorem sndProj_pair_iff {a b c : U} :
    sndProj pair X (pair a b) c ↔ X a ∧ X b ∧ c = b := by
  constructor
  · rintro ⟨d, hd, hc, heq⟩
    obtain ⟨h₁, h₂⟩ := hinj heq
    cases h₁
    cases h₂
    exact ⟨hd, hc, rfl⟩
  · rintro ⟨ha, hb, rfl⟩
    exact ⟨a, ha, hb, rfl⟩

theorem link23_iff {S : Rel U} {t v : U} :
    link23 pair X S t v ↔
      ∃ a b c, X a ∧ X b ∧ X c ∧ t = pair a b ∧
        v = pair a c ∧ S (pair a b) c := by
  constructor
  · rintro ⟨⟨a, ⟨b, ha, hb, ht⟩, ⟨d, _, _, hv⟩⟩,
      ⟨c, hS, ⟨e, _, hc, hv'⟩⟩⟩
    have hdc : d = c := (hinj (hv.symm.trans hv')).2
    subst d
    refine ⟨a, b, c, ha, hb, hc, ht, hv, ?_⟩
    simpa [ht] using hS
  · rintro ⟨a, b, c, ha, hb, hc, rfl, rfl, hS⟩
    exact ⟨⟨a, ⟨b, ha, hb, rfl⟩, ⟨c, ha, hc, rfl⟩⟩,
      ⟨c, hS, ⟨a, ha, hc, rfl⟩⟩⟩

/-- The first permutation, with the necessary support hypothesis explicit. -/
theorem swap23_iff {S : Rel U} (hS : Supported pair X S) {t b : U} :
    swap23 pair X S t b ↔ target23 pair S t b := by
  constructor
  · rintro ⟨v, hK, hq⟩
    obtain ⟨a, d, c, _, _, _, hv, ht, hrel⟩ :=
      (link23_iff hinj).mp hK
    obtain ⟨e, _, _, hv'⟩ := hq
    have hdb : d = b := (hinj (hv.symm.trans hv')).2
    subst d
    exact ⟨a, c, ht, hrel⟩
  · rintro ⟨a, c, ht, hrel⟩
    obtain ⟨a', b', ha', hb', hc, hab⟩ := hS hrel
    obtain ⟨haa', hbb'⟩ := hinj hab
    subst a'
    subst b'
    refine ⟨pair a b, ?_, ⟨a, ha', hb', rfl⟩⟩
    exact (link23_iff hinj).mpr
      ⟨a, b, c, ha', hb', hc, rfl, ht, hrel⟩

theorem swap23_eq_target {S : Rel U} (hS : Supported pair X S) :
    swap23 pair X S = target23 pair S := by
  funext t b
  exact propext (swap23_iff hinj hS)

theorem link12_iff {t v : U} :
    link12 pair X t v ↔
      ∃ a b, X a ∧ X b ∧ t = pair a b ∧ v = pair b a := by
  constructor
  · rintro ⟨⟨a, ⟨b, ha, hb, ht⟩, ⟨c, _, _, hv⟩⟩,
      ⟨d, ⟨e, _, _, ht'⟩, ⟨f, _, _, hv'⟩⟩⟩
    have hbd : b = d := (hinj (ht.symm.trans ht')).2
    have hcd : c = d := (hinj (hv.symm.trans hv')).1
    subst d
    subst c
    exact ⟨a, b, ha, hb, ht, hv⟩
  · rintro ⟨a, b, ha, hb, rfl, rfl⟩
    exact ⟨⟨a, ⟨b, ha, hb, rfl⟩, ⟨b, hb, ha, rfl⟩⟩,
      ⟨b, ⟨a, ha, hb, rfl⟩, ⟨a, hb, ha, rfl⟩⟩⟩

/-- The second adjacent transposition.  Together with `swap23`, this
provides the two generators of the permutations of three coordinates. -/
theorem swap12_iff {S : Rel U} (hS : Supported pair X S) {t c : U} :
    swap12 pair X S t c ↔ target12 pair S t c := by
  constructor
  · rintro ⟨v, hJ, hrel⟩
    obtain ⟨a, b, _, _, hv, ht⟩ := (link12_iff hinj).mp hJ
    refine ⟨a, b, ht, ?_⟩
    simpa [hv] using hrel
  · rintro ⟨a, b, ht, hrel⟩
    obtain ⟨a', b', ha', hb', _, hab⟩ := hS hrel
    obtain ⟨haa', hbb'⟩ := hinj hab
    subst a'
    subst b'
    exact ⟨pair a b,
      (link12_iff hinj).mpr ⟨a, b, ha', hb', rfl, ht⟩, hrel⟩

theorem swap12_eq_target {S : Rel U} (hS : Supported pair X S) :
    swap12 pair X S = target12 pair S := by
  funext t c
  exact propext (swap12_iff hinj hS)

end Proofs

/-! ## Closure consequences -/

/-- Exactly the algebraic closure conditions needed by the formulas. -/
structure AlgebraClosed {U : Type u} (C : Rel U → Prop) : Prop where
  converse_mem : ∀ {r}, C r → C (converse r)
  inter_mem : ∀ {r s}, C r → C s → C (inter r s)
  comp_mem : ∀ {r s}, C r → C s → C (comp r s)

theorem swap23_mem {U : Type u} {pair : U → U → U} {X : Pred U}
    {S : Rel U} {C : Rel U → Prop} (hC : AlgebraClosed C)
    (hp : C (fstProj pair X)) (hq : C (sndProj pair X)) (hS : C S) :
    C (swap23 pair X S) := by
  exact hC.comp_mem
    (hC.converse_mem (hC.inter_mem
      (hC.comp_mem hp (hC.converse_mem hp))
      (hC.comp_mem hS (hC.converse_mem hq)))) hq

theorem swap12_mem {U : Type u} {pair : U → U → U} {X : Pred U}
    {S : Rel U} {C : Rel U → Prop} (hC : AlgebraClosed C)
    (hp : C (fstProj pair X)) (hq : C (sndProj pair X)) (hS : C S) :
    C (swap12 pair X S) := by
  exact hC.comp_mem
    (hC.converse_mem (hC.inter_mem
      (hC.comp_mem hp (hC.converse_mem hq))
      (hC.comp_mem hq (hC.converse_mem hp)))) hS

theorem target23_mem {U : Type u} {pair : U → U → U} {X : Pred U}
    {S : Rel U} {C : Rel U → Prop} (hinj : PairInjective pair)
    (hC : AlgebraClosed C) (hp : C (fstProj pair X))
    (hq : C (sndProj pair X)) (hS : C S) (hsupport : Supported pair X S) :
    C (target23 pair S) := by
  rw [← swap23_eq_target hinj hsupport]
  exact swap23_mem hC hp hq hS

theorem target12_mem {U : Type u} {pair : U → U → U} {X : Pred U}
    {S : Rel U} {C : Rel U → Prop} (hinj : PairInjective pair)
    (hC : AlgebraClosed C) (hp : C (fstProj pair X))
    (hq : C (sndProj pair X)) (hS : C S) (hsupport : Supported pair X S) :
    C (target12 pair S) := by
  rw [← swap12_eq_target hinj hsupport]
  exact swap12_mem hC hp hq hS

/-! ## Literal sets of coded triples -/

def encodeRel {U : Type u} (pair : U → U → U) (r : Rel U) : Pred U :=
  fun z => ∃ a b, r a b ∧ z = pair a b

def decodeSet {U : Type u} (pair : U → U → U) (s : Pred U) : Rel U :=
  fun a b => s (pair a b)

def CubeSupported {U : Type u} (pair : U → U → U) (X S : Pred U) : Prop :=
  ∀ {t}, S t → ∃ a b c, X a ∧ X b ∧ X c ∧ t = pair (pair a b) c

theorem cubeSupported_decodeSet {U : Type u} {pair : U → U → U}
    {X S : Pred U} (hinj : PairInjective pair)
    (hS : CubeSupported pair X S) : Supported pair X (decodeSet pair S) := by
  intro t c h
  obtain ⟨a, b, d, ha, hb, hd, heq⟩ := hS h
  obtain ⟨ht, hcd⟩ := hinj heq
  subst d
  exact ⟨a, b, ha, hb, hd, ht⟩

/-- Exactly the set equality requested in the question: `(a,b,c)`
is the left-associated code `pair (pair a b) c`. -/
theorem encoded_swap23_eq {U : Type u} {pair : U → U → U}
    {X S : Pred U} (hinj : PairInjective pair)
    (hS : CubeSupported pair X S) :
    encodeRel pair (swap23 pair X (decodeSet pair S)) =
      (fun z => ∃ a b c, S (pair (pair a b) c) ∧ z = pair (pair a c) b) := by
  funext z
  apply propext
  constructor
  · rintro ⟨t, b, hswap, hz⟩
    obtain ⟨a, c, ht, hrel⟩ :=
      (swap23_iff hinj (cubeSupported_decodeSet hinj hS)).mp hswap
    refine ⟨a, b, c, hrel, ?_⟩
    simpa [ht] using hz
  · rintro ⟨a, b, c, hrel, hz⟩
    refine ⟨pair a c, b, ?_, hz⟩
    exact (swap23_iff hinj (cubeSupported_decodeSet hinj hS)).mpr
      ⟨a, c, rfl, hrel⟩

theorem encoded_swap12_eq {U : Type u} {pair : U → U → U}
    {X S : Pred U} (hinj : PairInjective pair)
    (hS : CubeSupported pair X S) :
    encodeRel pair (swap12 pair X (decodeSet pair S)) =
      (fun z => ∃ a b c, S (pair (pair a b) c) ∧ z = pair (pair b a) c) := by
  funext z
  apply propext
  constructor
  · rintro ⟨t, c, hswap, hz⟩
    obtain ⟨a, b, ht, hrel⟩ :=
      (swap12_iff hinj (cubeSupported_decodeSet hinj hS)).mp hswap
    refine ⟨a, b, c, hrel, ?_⟩
    simpa [ht] using hz
  · rintro ⟨a, b, c, hrel, hz⟩
    refine ⟨pair b a, c, ?_, hz⟩
    exact (swap12_iff hinj (cubeSupported_decodeSet hinj hS)).mpr
      ⟨a, b, rfl, hrel⟩

/-! ## The original domain issue and the enlarged-domain repair -/

/-- A triple lies in the domain of the original first projection exactly
when its inner pair and its last coordinate belong to `X`. -/
theorem original_outer_domain_iff {U : Type u} {pair : U → U → U}
    {X : Pred U} (hinj : PairInjective pair) (a b c : U) :
    domain (fstProj pair X) (pair (pair a b) c) ↔ X (pair a b) ∧ X c := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hab, hc, _⟩ := (fstProj_pair_iff hinj).mp hy
    exact ⟨hab, hc⟩
  · rintro ⟨hab, hc⟩
    exact ⟨pair a b, c, hab, hc, rfl⟩

theorem missing_inner_pair_blocks_original_projection {U : Type u}
    {pair : U → U → U} {X : Pred U} (hinj : PairInjective pair)
    (a b c : U) (hmissing : ¬ X (pair a b)) :
    ¬ domain (fstProj pair X) (pair (pair a b) c) := by
  intro h
  exact hmissing ((original_outer_domain_iff hinj a b c).mp h).1

def enlarged {U : Type u} (pair : U → U → U) (X : Pred U) : Pred U :=
  fun z => X z ∨ ∃ a b, X a ∧ X b ∧ z = pair a b

theorem enlarged_outer_first {U : Type u} {pair : U → U → U}
    {X : Pred U} {a b c : U} (ha : X a) (hb : X b) (hc : X c) :
    fstProj pair (enlarged pair X) (pair (pair a b) c) (pair a b) := by
  exact ⟨c, Or.inr ⟨a, b, ha, hb, rfl⟩, Or.inl hc, rfl⟩

theorem enlarged_outer_second {U : Type u} {pair : U → U → U}
    {X : Pred U} {a b c : U} (ha : X a) (hb : X b) (hc : X c) :
    sndProj pair (enlarged pair X) (pair (pair a b) c) c := by
  exact ⟨pair a b, Or.inr ⟨a, b, ha, hb, rfl⟩, Or.inl hc, rfl⟩

/-- Enlarging the ambient set fixes the outer projection; composing once
more with the original first projection then extracts `a`. -/
theorem enlarged_extract_first {U : Type u} {pair : U → U → U}
    {X S : Pred U} {a b c : U} (ha : X a) (hb : X b) (hc : X c)
    (hS : S (pair (pair a b) c)) :
    comp (restrictDomain S (fstProj pair (enlarged pair X)))
      (fstProj pair X) (pair (pair a b) c) a := by
  exact ⟨pair a b, ⟨hS, enlarged_outer_first ha hb hc⟩,
    ⟨b, ha, hb, rfl⟩⟩

end OperationalUniverses.Relational
