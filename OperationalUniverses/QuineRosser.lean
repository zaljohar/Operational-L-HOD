import OperationalUniverses.Hereditary

/-!
# Hereditary preservation for Quine--Rosser style tagging

`Coding` records the semantic laws needed from an ambient set universe and its
tagged ordered-pair coding.  For the usual Quine--Rosser coding, `finite` is the
predicate of being a finite ordinal, `tag0` shifts finite-ordinal members by one,
and `tag1` additionally inserts the empty set.  Both tags leave nonfinite
members unchanged.

This file does not construct an ambient ZF universe or an instance of `Coding`.
All semantic laws and the ordinary closure assumptions on `C` are explicit
parameters.  In particular, hereditary preservation of pairing and decoding is
PROVED below; it is not included among the parameters.
-/

namespace OperationalUniverses.QuineRosser

open OperationalUniverses.Hereditary

universe u

/-- Semantic laws of sets and a surjective tagged ordered-pair coding.
The `tag*_nonfinite` fields isolate the finite exceptions in QR's tags. -/
structure Coding (U : Type u) where
  mem : U → U → Prop
  empty : U
  singleton : U → U
  union : U → U
  pair : U → U → U
  fst : U → U
  snd : U → U
  finite : Pred U
  tag0 : U → U
  tag1 : U → U
  ext : ∀ a b, (∀ z, mem z a ↔ mem z b) → a = b
  not_mem_empty : ∀ z, ¬ mem z empty
  mem_singleton : ∀ x z, mem z (singleton x) ↔ z = x
  mem_union : ∀ x z, mem z (union x) ↔ ∃ y, mem y x ∧ mem z y
  finite_transitive : TransitiveClass mem finite
  tag0_nonfinite : ∀ x z, ¬ finite z → (mem z (tag0 x) ↔ mem z x)
  tag1_nonfinite : ∀ x z, ¬ finite z → (mem z (tag1 x) ↔ mem z x)
  mem_pair : ∀ a b z, mem z (pair a b) ↔
    (∃ x, mem x a ∧ z = tag0 x) ∨ (∃ y, mem y b ∧ z = tag1 y)
  fst_pair : ∀ a b, fst (pair a b) = a
  snd_pair : ∀ a b, snd (pair a b) = b
  pair_fst_snd : ∀ z, pair (fst z) (snd z) = z

variable {U : Type u}

theorem union_singleton (q : Coding U) (x : U) :
    q.union (q.singleton x) = x := by
  apply q.ext
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := (q.mem_union (q.singleton x) z).mp hz
    have hyx : y = x := (q.mem_singleton x y).mp hy
    simpa only [hyx] using hzy
  · intro hz
    exact (q.mem_union (q.singleton x) z).mpr
      ⟨x, (q.mem_singleton x x).mpr rfl, hz⟩

theorem pair_singleton_empty (q : Coding U) (x : U) :
    q.pair (q.singleton x) q.empty = q.singleton (q.tag0 x) := by
  apply q.ext
  intro z
  constructor
  · intro hz
    cases (q.mem_pair (q.singleton x) q.empty z).mp hz with
    | inl h =>
      obtain ⟨y, hy, hzy⟩ := h
      have hyx : y = x := (q.mem_singleton x y).mp hy
      apply (q.mem_singleton (q.tag0 x) z).mpr
      simpa only [hyx] using hzy
    | inr h =>
      obtain ⟨y, hy, _⟩ := h
      exact False.elim (q.not_mem_empty y hy)
  · intro hz
    exact (q.mem_pair (q.singleton x) q.empty z).mpr
      (Or.inl ⟨x, (q.mem_singleton x x).mpr rfl,
        (q.mem_singleton (q.tag0 x) z).mp hz⟩)

theorem pair_empty_singleton (q : Coding U) (x : U) :
    q.pair q.empty (q.singleton x) = q.singleton (q.tag1 x) := by
  apply q.ext
  intro z
  constructor
  · intro hz
    cases (q.mem_pair q.empty (q.singleton x) z).mp hz with
    | inl h =>
      obtain ⟨y, hy, _⟩ := h
      exact False.elim (q.not_mem_empty y hy)
    | inr h =>
      obtain ⟨y, hy, hzy⟩ := h
      have hyx : y = x := (q.mem_singleton x y).mp hy
      apply (q.mem_singleton (q.tag1 x) z).mpr
      simpa only [hyx] using hzy
  · intro hz
    exact (q.mem_pair q.empty (q.singleton x) z).mpr
      (Or.inr ⟨x, (q.mem_singleton x x).mpr rfl,
        (q.mem_singleton (q.tag1 x) z).mp hz⟩)

/-- Ordinary closure of a class under the available set operations.
The finite-object clause is separate and explicit. -/
structure Closed (q : Coding U) (C : Pred U) : Prop where
  empty_closed : C q.empty
  singleton_closed : ∀ {x}, C x → C (q.singleton x)
  union_closed : ∀ {x}, C x → C (q.union x)
  pair_closed : ∀ {x y}, C x → C y → C (q.pair x y)
  fst_closed : ∀ {x}, C x → C (q.fst x)
  snd_closed : ∀ {x}, C x → C (q.snd x)
  finite_closed : ∀ {x}, q.finite x → C x

variable {q : Coding U} {C : Pred U}

theorem tag0_closed (hC : Closed q C) {x : U} (hx : C x) :
    C (q.tag0 x) := by
  have h := hC.union_closed
    (hC.pair_closed (hC.singleton_closed hx) hC.empty_closed)
  simpa only [pair_singleton_empty q x, union_singleton q (q.tag0 x)] using h

theorem tag1_closed (hC : Closed q C) {x : U} (hx : C x) :
    C (q.tag1 x) := by
  have h := hC.union_closed
    (hC.pair_closed hC.empty_closed (hC.singleton_closed hx))
  simpa only [pair_empty_singleton q x, union_singleton q (q.tag1 x)] using h

theorem of_tag0_closed (hC : Closed q C) {x : U} (hx : C (q.tag0 x)) :
    C x := by
  have h := hC.union_closed (hC.fst_closed (hC.singleton_closed hx))
  have heq : q.union (q.fst (q.singleton (q.tag0 x))) = x := by
    rw [← pair_singleton_empty q x, q.fst_pair, union_singleton]
  simpa only [heq] using h

theorem of_tag1_closed (hC : Closed q C) {x : U} (hx : C (q.tag1 x)) :
    C x := by
  have h := hC.union_closed (hC.snd_closed (hC.singleton_closed hx))
  have heq : q.union (q.snd (q.singleton (q.tag1 x))) = x := by
    rw [← pair_empty_singleton q x, q.snd_pair, union_singleton]
  simpa only [heq] using h

theorem finite_hereditary (hC : Closed q C) {x : U} (hx : q.finite x) :
    Her q.mem C x := by
  intro y hxy
  exact hC.finite_closed (transitive_reach q.finite_transitive hxy hx)

theorem tag0_hereditary (hC : Closed q C) {x : U}
    (hx : Her q.mem C x) : Her q.mem C (q.tag0 x) := by
  classical
  apply (her_iff_self_and_children (mem := q.mem) (C := C) (q.tag0 x)).mpr
  refine ⟨tag0_closed hC (her_self hx), ?_⟩
  intro y hy
  by_cases hfin : q.finite y
  · exact finite_hereditary hC hfin
  · exact her_child hx ((q.tag0_nonfinite x y hfin).mp hy)

theorem tag1_hereditary (hC : Closed q C) {x : U}
    (hx : Her q.mem C x) : Her q.mem C (q.tag1 x) := by
  classical
  apply (her_iff_self_and_children (mem := q.mem) (C := C) (q.tag1 x)).mpr
  refine ⟨tag1_closed hC (her_self hx), ?_⟩
  intro y hy
  by_cases hfin : q.finite y
  · exact finite_hereditary hC hfin
  · exact her_child hx ((q.tag1_nonfinite x y hfin).mp hy)

theorem of_tag0_hereditary (hC : Closed q C) {x : U}
    (hx : Her q.mem C (q.tag0 x)) : Her q.mem C x := by
  classical
  apply (her_iff_self_and_children (mem := q.mem) (C := C) x).mpr
  refine ⟨of_tag0_closed hC (her_self hx), ?_⟩
  intro y hy
  by_cases hfin : q.finite y
  · exact finite_hereditary hC hfin
  · exact her_child hx ((q.tag0_nonfinite x y hfin).mpr hy)

theorem of_tag1_hereditary (hC : Closed q C) {x : U}
    (hx : Her q.mem C (q.tag1 x)) : Her q.mem C x := by
  classical
  apply (her_iff_self_and_children (mem := q.mem) (C := C) x).mpr
  refine ⟨of_tag1_closed hC (her_self hx), ?_⟩
  intro y hy
  by_cases hfin : q.finite y
  · exact finite_hereditary hC hfin
  · exact her_child hx ((q.tag1_nonfinite x y hfin).mpr hy)

/-- QR pairing preserves hereditary membership; this follows from the tag
membership laws and ordinary closure, without a hereditary-pair hypothesis. -/
theorem pair_hereditary (hC : Closed q C) {a b : U}
    (ha : Her q.mem C a) (hb : Her q.mem C b) :
    Her q.mem C (q.pair a b) := by
  apply (her_iff_self_and_children (mem := q.mem) (C := C) (q.pair a b)).mpr
  refine ⟨hC.pair_closed (her_self ha) (her_self hb), ?_⟩
  intro z hz
  cases (q.mem_pair a b z).mp hz with
  | inl h =>
    obtain ⟨x, hx, hzx⟩ := h
    rw [hzx]
    exact tag0_hereditary hC (her_child ha hx)
  | inr h =>
    obtain ⟨x, hx, hzx⟩ := h
    rw [hzx]
    exact tag1_hereditary hC (her_child hb hx)

theorem fst_hereditary (hC : Closed q C) {z : U}
    (hz : Her q.mem C z) : Her q.mem C (q.fst z) := by
  apply (her_iff_self_and_children (mem := q.mem) (C := C) (q.fst z)).mpr
  refine ⟨hC.fst_closed (her_self hz), ?_⟩
  intro x hx
  have htag : q.mem (q.tag0 x) (q.pair (q.fst z) (q.snd z)) :=
    (q.mem_pair (q.fst z) (q.snd z) (q.tag0 x)).mpr
      (Or.inl ⟨x, hx, rfl⟩)
  rw [q.pair_fst_snd] at htag
  exact of_tag0_hereditary hC (her_child hz htag)

theorem snd_hereditary (hC : Closed q C) {z : U}
    (hz : Her q.mem C z) : Her q.mem C (q.snd z) := by
  apply (her_iff_self_and_children (mem := q.mem) (C := C) (q.snd z)).mpr
  refine ⟨hC.snd_closed (her_self hz), ?_⟩
  intro x hx
  have htag : q.mem (q.tag1 x) (q.pair (q.fst z) (q.snd z)) :=
    (q.mem_pair (q.fst z) (q.snd z) (q.tag1 x)).mpr
      (Or.inr ⟨x, hx, rfl⟩)
  rw [q.pair_fst_snd] at htag
  exact of_tag1_hereditary hC (her_child hz htag)

theorem pair_hereditary_iff (hC : Closed q C) (a b : U) :
    Her q.mem C (q.pair a b) ↔ Her q.mem C a ∧ Her q.mem C b := by
  constructor
  · intro h
    have ha := fst_hereditary hC h
    have hb := snd_hereditary hC h
    rw [q.fst_pair] at ha
    rw [q.snd_pair] at hb
    exact ⟨ha, hb⟩
  · intro h
    exact pair_hereditary hC h.1 h.2

theorem empty_hereditary (hC : Closed q C) : Her q.mem C q.empty := by
  apply (her_iff_self_and_children (mem := q.mem) (C := C) q.empty).mpr
  refine ⟨hC.empty_closed, ?_⟩
  intro y hy
  exact False.elim (q.not_mem_empty y hy)

theorem singleton_hereditary (hC : Closed q C) {x : U}
    (hx : Her q.mem C x) : Her q.mem C (q.singleton x) := by
  apply (her_iff_self_and_children (mem := q.mem) (C := C) (q.singleton x)).mpr
  refine ⟨hC.singleton_closed (her_self hx), ?_⟩
  intro y hy
  have hyx : y = x := (q.mem_singleton x y).mp hy
  rw [hyx]
  exact hx

theorem union_hereditary (hC : Closed q C) {x : U}
    (hx : Her q.mem C x) : Her q.mem C (q.union x) := by
  apply (her_iff_self_and_children (mem := q.mem) (C := C) (q.union x)).mpr
  refine ⟨hC.union_closed (her_self hx), ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := (q.mem_union x y).mp hy
  exact her_child (her_child hx hz) hyz

/-- Ordinary closure passes to the hereditary subclass for all the primitive
operations needed in the QR transitivity argument. -/
theorem hereditary_closed (hC : Closed q C) : Closed q (Her q.mem C) where
  empty_closed := empty_hereditary hC
  singleton_closed := singleton_hereditary hC
  union_closed := union_hereditary hC
  pair_closed := pair_hereditary hC
  fst_closed := fst_hereditary hC
  snd_closed := snd_hereditary hC
  finite_closed := finite_hereditary hC

end OperationalUniverses.QuineRosser
