import OperationalUniverses.QuineRosser
import OperationalUniverses.HierarchyTransitivity

/-!
# Transitivity of the generated hierarchy with QR coding

This module connects the QR hereditary proof to the exact finite generation
rules.  `QRExtras` supplies semantic laws of the coding on the SAME operations
as `SetOps`.  Coordinate decoding is proved to equal unary union of the domain
of a singleton relation (with converse for the second coordinate).  Therefore
closure under coordinate decoding is derived from the actual generation rules.

The final transitivity theorem assumes semantic operation laws, a nonempty
directed successor hierarchy, well-founded earlier origins, and inclusion of
the finite objects.  It does NOT assume hereditary preservation of pairing,
hereditary preservation of decoding, or transitivity of the global class.

An ambient ZF model, its standard QR definitions, and the ordinal recursion
must still instantiate the displayed semantic and hierarchy parameters.
-/

namespace OperationalUniverses.QRCodedHierarchy

open OperationalUniverses.StageClosure
open OperationalUniverses.Hereditary
open OperationalUniverses.HierarchyTransitivity

universe u v

/-- QR data on the operations of the generated hierarchy.  The exact converse
law is used to derive the second-coordinate decoding formula. -/
structure QRExtras {U : Type u} (ops : SetOps U) where
  fst : U → U
  snd : U → U
  finite : Pred U
  tag0 : U → U
  tag1 : U → U
  ext : ∀ a b, (∀ z, ops.mem z a ↔ ops.mem z b) → a = b
  mem_singleton : ∀ x z, ops.mem z (ops.singleton x) ↔ z = x
  mem_union : ∀ x z, ops.mem z (ops.unionSet x) ↔
    ∃ y, ops.mem y x ∧ ops.mem z y
  finite_transitive : TransitiveClass ops.mem finite
  tag0_nonfinite : ∀ x z, ¬ finite z →
    (ops.mem z (tag0 x) ↔ ops.mem z x)
  tag1_nonfinite : ∀ x z, ¬ finite z →
    (ops.mem z (tag1 x) ↔ ops.mem z x)
  mem_pair : ∀ a b z, ops.mem z (ops.pair a b) ↔
    (∃ x, ops.mem x a ∧ z = tag0 x) ∨
    (∃ y, ops.mem y b ∧ z = tag1 y)
  fst_pair : ∀ a b, fst (ops.pair a b) = a
  snd_pair : ∀ a b, snd (ops.pair a b) = b
  pair_fst_snd : ∀ z, ops.pair (fst z) (snd z) = z
  converse_mem : ∀ a b r,
    ops.mem (ops.pair a b) (ops.converse r) ↔
      ops.mem (ops.pair b a) r

variable {U : Type u} {ops : SetOps U}

/-- The compatibility is definitional: membership, empty set, singleton,
union, and ordered pairing are the fields of the original `SetOps`. -/
def QRExtras.coding (e : QRExtras ops) (laws : SupportLaws ops) :
    QuineRosser.Coding U where
  mem := ops.mem
  empty := ops.empty
  singleton := ops.singleton
  union := ops.unionSet
  pair := ops.pair
  fst := e.fst
  snd := e.snd
  finite := e.finite
  tag0 := e.tag0
  tag1 := e.tag1
  ext := e.ext
  not_mem_empty := fun _ h => laws.empty_support h
  mem_singleton := e.mem_singleton
  mem_union := e.mem_union
  finite_transitive := e.finite_transitive
  tag0_nonfinite := e.tag0_nonfinite
  tag1_nonfinite := e.tag1_nonfinite
  mem_pair := e.mem_pair
  fst_pair := e.fst_pair
  snd_pair := e.snd_pair
  pair_fst_snd := e.pair_fst_snd

theorem QRExtras.pair_injective (e : QRExtras ops) {a b c d : U}
    (h : ops.pair a b = ops.pair c d) : a = c ∧ b = d := by
  have hfst := congrArg e.fst h
  have hsnd := congrArg e.snd h
  rw [e.fst_pair, e.fst_pair] at hfst
  rw [e.snd_pair, e.snd_pair] at hsnd
  exact ⟨hfst, hsnd⟩

theorem QRExtras.domain_singleton_pair (e : QRExtras ops)
    (laws : SupportLaws ops) (a b : U) :
    ops.domain (ops.singleton (ops.pair a b)) = ops.singleton a := by
  apply e.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hxy⟩ := laws.domain_mem.mp hx
    have hp : ops.pair x y = ops.pair a b :=
      (e.mem_singleton (ops.pair a b) (ops.pair x y)).mp hxy
    exact (e.mem_singleton a x).mpr (e.pair_injective hp).1
  · intro hx
    have hxa : x = a := (e.mem_singleton a x).mp hx
    apply laws.domain_mem.mpr
    refine ⟨b, ?_⟩
    apply (e.mem_singleton (ops.pair a b) (ops.pair x b)).mpr
    rw [hxa]

theorem QRExtras.domain_converse_singleton_pair (e : QRExtras ops)
    (laws : SupportLaws ops) (a b : U) :
    ops.domain (ops.converse (ops.singleton (ops.pair a b))) =
      ops.singleton b := by
  apply e.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hxy⟩ := laws.domain_mem.mp hx
    have hyx := (e.converse_mem x y (ops.singleton (ops.pair a b))).mp hxy
    have hp : ops.pair y x = ops.pair a b :=
      (e.mem_singleton (ops.pair a b) (ops.pair y x)).mp hyx
    exact (e.mem_singleton b x).mpr (e.pair_injective hp).2
  · intro hx
    have hxb : x = b := (e.mem_singleton b x).mp hx
    apply laws.domain_mem.mpr
    refine ⟨a, ?_⟩
    apply (e.converse_mem x a (ops.singleton (ops.pair a b))).mpr
    apply (e.mem_singleton (ops.pair a b) (ops.pair a x)).mpr
    rw [hxb]

/-- The first coordinate is obtained by actual generation operations. -/
theorem QRExtras.fst_formula (e : QRExtras ops) (laws : SupportLaws ops)
    (z : U) :
    ops.unionSet (ops.domain (ops.singleton z)) = e.fst z := by
  have hdom : ops.domain (ops.singleton z) = ops.singleton (e.fst z) := by
    have h := e.domain_singleton_pair laws (e.fst z) (e.snd z)
    simpa only [e.pair_fst_snd z] using h
  rw [hdom, ops.union_singleton]

/-- The second coordinate uses converse before taking the domain. -/
theorem QRExtras.snd_formula (e : QRExtras ops) (laws : SupportLaws ops)
    (z : U) :
    ops.unionSet (ops.domain (ops.converse (ops.singleton z))) = e.snd z := by
  have hdom : ops.domain (ops.converse (ops.singleton z)) =
      ops.singleton (e.snd z) := by
    have h := e.domain_converse_singleton_pair laws (e.fst z) (e.snd z)
    simpa only [e.pair_fst_snd z] using h
  rw [hdom, ops.union_singleton]

theorem global_fst {I : Type v} (e : QRExtras ops) (laws : SupportLaws ops)
    (H : SuccessorHierarchy ops I) {z : U} (hz : Global H z) :
    Global H (e.fst z) := by
  have h := global_unionSet H (global_domain H (global_singleton H hz))
  simpa only [e.fst_formula laws z] using h

theorem global_snd {I : Type v} (e : QRExtras ops) (laws : SupportLaws ops)
    (H : SuccessorHierarchy ops I) {z : U} (hz : Global H z) :
    Global H (e.snd z) := by
  have h := global_unionSet H
    (global_domain H (global_converse H (global_singleton H hz)))
  simpa only [e.snd_formula laws z] using h

/-- The ordinary closure package needed by the QR hereditary theorem is
derived from the generation rules.  Only inclusion of finite objects is an
additional hypothesis. -/
theorem global_closed {I : Type v} (e : QRExtras ops) (laws : SupportLaws ops)
    (H : SuccessorHierarchy ops I) (hI : Nonempty I) (hdir : Directed H)
    (hfinite : ∀ x, e.finite x → Global H x) :
    QuineRosser.Closed (e.coding laws) (Global H) where
  empty_closed := global_empty H hI
  singleton_closed := global_singleton H
  union_closed := global_unionSet H
  pair_closed := global_point_pair H hdir
  fst_closed := global_fst e laws H
  snd_closed := global_snd e laws H
  finite_closed := fun {x} hx => hfinite x hx

/-- All stage members are hereditary in the global class.  The QR
preservation and decoding obligations are discharged internally. -/
theorem all_stage_elements_hereditary {I : Type v}
    (e : QRExtras ops) (laws : SupportLaws ops)
    (H : SuccessorHierarchy ops I) (hI : Nonempty I) (hdir : Directed H)
    (hfinite : ∀ x, e.finite x → Global H x)
    (lt : I → I → Prop) (hwf : WellFounded lt)
    (horigins : EarlierOrigins H lt) :
    ∀ i x, ops.mem x (H.stage i) → Her ops.mem (Global H) x := by
  have hC := global_closed e laws H hI hdir hfinite
  apply HierarchyTransitivity.all_stage_elements_hereditary laws H lt hwf horigins
  · intro a b ha hb
    exact QuineRosser.pair_hereditary hC ha hb
  · intro a b hab
    exact (QuineRosser.pair_hereditary_iff hC a b).mp hab

/-- Transitivity of the actual stage union, obtained from semantic QR laws
and the hierarchy's well-founded construction.  It is not an assumption. -/
theorem global_transitive {I : Type v}
    (e : QRExtras ops) (laws : SupportLaws ops)
    (H : SuccessorHierarchy ops I) (hI : Nonempty I) (hdir : Directed H)
    (hfinite : ∀ x, e.finite x → Global H x)
    (lt : I → I → Prop) (hwf : WellFounded lt)
    (horigins : EarlierOrigins H lt) :
    TransitiveClass ops.mem (Global H) := by
  have hC := global_closed e laws H hI hdir hfinite
  apply HierarchyTransitivity.global_transitive laws H lt hwf horigins
  · intro a b ha hb
    exact QuineRosser.pair_hereditary hC ha hb
  · intro a b hab
    exact (QuineRosser.pair_hereditary_iff hC a b).mp hab

end OperationalUniverses.QRCodedHierarchy
