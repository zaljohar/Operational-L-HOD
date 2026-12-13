import OperationalUniverses.QRCodedHierarchy
import OperationalUniverses.Relations

/-!
# The ten Jech-style Godel operations from the original global closure

The membership specifications in `Closed` are the ten operations of Jech,
Set Theory, Definition 13.6: unordered pairing, product, restricted membership,
difference, intersection, union, domain, converse, swap23, and the three-cycle.
They use the designated ordered-pair coding and left-associated triples.

This module derives these closures for the actual generated global class.
The assumptions are natural semantic equations, transitivity, and the
set-sized stage-bound property.  No Godel-closure hypothesis is assumed.

The reference inner-model theorem must still be instantiated for this coding,
or connected to a development using a different coding such as Kuratowski's.
-/

namespace OperationalUniverses.GodelBasis

open StageClosure Hereditary HierarchyTransitivity QRCodedHierarchy

universe u v

/-- Exact semantic laws additional to the support laws and QR data. -/
structure ExactLaws {U : Type u} (ops : SetOps U) : Prop where
  binaryUnion_mem : ∀ z X Y, ops.mem z (ops.binaryUnion X Y) ↔
    ops.mem z X ∨ ops.mem z Y
  intersection_mem : ∀ z X Y, ops.mem z (ops.intersection X Y) ↔
    ops.mem z X ∧ ops.mem z Y
  difference_mem : ∀ z X Y, ops.mem z (ops.difference X Y) ↔
    ops.mem z X ∧ ¬ ops.mem z Y
  product_mem : ∀ z X Y, ops.mem z (ops.product X Y) ↔
    ∃ a b, ops.mem a X ∧ ops.mem b Y ∧ z = ops.pair a b
  membershipRel_mem : ∀ a b X,
    ops.mem (ops.pair a b) (ops.membershipRel X) ↔
      ops.mem a X ∧ ops.mem b X ∧ ops.mem a b
  proj1_mem : ∀ t a X, ops.mem (ops.pair t a) (ops.proj1 X) ↔
    ∃ b, ops.mem a X ∧ ops.mem b X ∧ t = ops.pair a b
  proj2_mem : ∀ t b X, ops.mem (ops.pair t b) (ops.proj2 X) ↔
    ∃ a, ops.mem a X ∧ ops.mem b X ∧ t = ops.pair a b
  compose_mem : ∀ a c R S, ops.mem (ops.pair a c) (ops.compose R S) ↔
    ∃ b, ops.mem (ops.pair a b) R ∧ ops.mem (ops.pair b c) S

variable {U : Type u} {ops : SetOps U}

def rel (ops : SetOps U) (A : U) : Relational.Rel U :=
  fun a b => ops.mem (ops.pair a b) A

def rangeSet (ops : SetOps U) (A : U) : U := ops.domain (ops.converse A)

/-- A generated set containing all coordinates of all left-associated triples
that occur in `S`. -/
def coordinateSupport (ops : SetOps U) (S : U) : U :=
  ops.binaryUnion
    (ops.binaryUnion (ops.domain (ops.domain S)) (rangeSet ops (ops.domain S)))
    (rangeSet ops S)

theorem coordinateSupport_contains (e : QRExtras ops) (laws : SupportLaws ops)
    (ex : ExactLaws ops) {S a b c : U}
    (h : ops.mem (ops.pair (ops.pair a b) c) S) :
    ops.mem a (coordinateSupport ops S) ∧
    ops.mem b (coordinateSupport ops S) ∧
    ops.mem c (coordinateSupport ops S) := by
  have hab : ops.mem (ops.pair a b) (ops.domain S) := laws.domain_mem.mpr ⟨c, h⟩
  have ha : ops.mem a (ops.domain (ops.domain S)) := laws.domain_mem.mpr ⟨b, hab⟩
  have hb : ops.mem b (rangeSet ops (ops.domain S)) :=
    laws.domain_mem.mpr ⟨a, (e.converse_mem b a (ops.domain S)).mpr hab⟩
  have hc : ops.mem c (rangeSet ops S) :=
    laws.domain_mem.mpr ⟨ops.pair a b, (e.converse_mem c (ops.pair a b) S).mpr h⟩
  exact ⟨(ex.binaryUnion_mem _ _ _).mpr
      (Or.inl ((ex.binaryUnion_mem _ _ _).mpr (Or.inl ha))),
    (ex.binaryUnion_mem _ _ _).mpr
      (Or.inl ((ex.binaryUnion_mem _ _ _).mpr (Or.inr hb))),
    (ex.binaryUnion_mem _ _ _).mpr (Or.inr hc)⟩

theorem supported_by_coordinateSupport (e : QRExtras ops)
    (laws : SupportLaws ops) (ex : ExactLaws ops) (S X : U)
    (hsub : ops.Subset (coordinateSupport ops S) X) :
    Relational.Supported ops.pair (fun a => ops.mem a X) (rel ops S) := by
  intro t c htc
  have htriple : ops.mem (ops.pair (ops.pair (e.fst t) (e.snd t)) c) S := by
    simpa only [e.pair_fst_snd t] using! htc
  obtain ⟨ha, hb, hc⟩ := coordinateSupport_contains e laws ex htriple
  exact ⟨e.fst t, e.snd t, hsub _ ha, hsub _ hb, hsub _ hc,
    (e.pair_fst_snd t).symm⟩

def link23Object (ops : SetOps U) (X S : U) : U :=
  ops.intersection
    (ops.compose (ops.proj1 X) (ops.converse (ops.proj1 X)))
    (ops.compose S (ops.converse (ops.proj2 X)))

def swap23Object (ops : SetOps U) (X S : U) : U :=
  ops.compose (ops.converse (link23Object ops X S)) (ops.proj2 X)

def link12Object (ops : SetOps U) (X : U) : U :=
  ops.intersection
    (ops.compose (ops.proj1 X) (ops.converse (ops.proj2 X)))
    (ops.compose (ops.proj2 X) (ops.converse (ops.proj1 X)))

def swap12Object (ops : SetOps U) (X S : U) : U :=
  ops.compose (ops.converse (link12Object ops X)) S

theorem rel_intersection (ex : ExactLaws ops) (A B : U) :
    rel ops (ops.intersection A B) = Relational.inter (rel ops A) (rel ops B) := by
  funext a b
  exact propext (ex.intersection_mem (ops.pair a b) A B)

theorem rel_converse (e : QRExtras ops) (A : U) :
    rel ops (ops.converse A) = Relational.converse (rel ops A) := by
  funext a b
  exact propext (e.converse_mem a b A)

theorem rel_compose (ex : ExactLaws ops) (A B : U) :
    rel ops (ops.compose A B) = Relational.comp (rel ops A) (rel ops B) := by
  funext a b
  exact propext (ex.compose_mem a b A B)

theorem rel_proj1 (ex : ExactLaws ops) (X : U) :
    rel ops (ops.proj1 X) = Relational.fstProj ops.pair (fun a => ops.mem a X) := by
  funext a b
  exact propext (ex.proj1_mem a b X)

theorem rel_proj2 (ex : ExactLaws ops) (X : U) :
    rel ops (ops.proj2 X) = Relational.sndProj ops.pair (fun a => ops.mem a X) := by
  funext a b
  exact propext (ex.proj2_mem a b X)

theorem rel_swap23 (e : QRExtras ops) (ex : ExactLaws ops) (X S : U) :
    rel ops (swap23Object ops X S) =
      Relational.swap23 ops.pair (fun a => ops.mem a X) (rel ops S) := by
  simp only [swap23Object, link23Object, rel_compose ex, rel_converse e,
    rel_intersection ex, rel_proj1 ex, rel_proj2 ex]
  rfl

theorem rel_swap12 (e : QRExtras ops) (ex : ExactLaws ops) (X S : U) :
    rel ops (swap12Object ops X S) =
      Relational.swap12 ops.pair (fun a => ops.mem a X) (rel ops S) := by
  simp only [swap12Object, link12Object, rel_compose ex, rel_converse e,
    rel_intersection ex, rel_proj1 ex, rel_proj2 ex]
  rfl

theorem swap23_spec (e : QRExtras ops) (ex : ExactLaws ops) (X S z : U)
    (hs : Relational.Supported ops.pair (fun a => ops.mem a X) (rel ops S)) :
    ops.mem z (swap23Object ops X S) ↔
      ∃ a b c, ops.mem (ops.pair (ops.pair a b) c) S ∧
        z = ops.pair (ops.pair a c) b := by
  constructor
  · intro hz
    have hr : rel ops (swap23Object ops X S) (e.fst z) (e.snd z) := by
      simpa only [rel, e.pair_fst_snd z] using hz
    rw [rel_swap23 e ex] at hr
    obtain ⟨a, c, ht, hS⟩ := (Relational.swap23_iff e.pair_injective hs).mp hr
    refine ⟨a, e.snd z, c, hS, ?_⟩
    calc
      z = ops.pair (e.fst z) (e.snd z) := (e.pair_fst_snd z).symm
      _ = ops.pair (ops.pair a c) (e.snd z) := by rw [ht]
  · rintro ⟨a, b, c, hS, rfl⟩
    change rel ops (swap23Object ops X S) (ops.pair a c) b
    rw [rel_swap23 e ex]
    exact (Relational.swap23_iff e.pair_injective hs).mpr ⟨a, c, rfl, hS⟩

theorem swap12_spec (e : QRExtras ops) (ex : ExactLaws ops) (X S z : U)
    (hs : Relational.Supported ops.pair (fun a => ops.mem a X) (rel ops S)) :
    ops.mem z (swap12Object ops X S) ↔
      ∃ a b c, ops.mem (ops.pair (ops.pair a b) c) S ∧
        z = ops.pair (ops.pair b a) c := by
  constructor
  · intro hz
    have hr : rel ops (swap12Object ops X S) (e.fst z) (e.snd z) := by
      simpa only [rel, e.pair_fst_snd z] using hz
    rw [rel_swap12 e ex] at hr
    obtain ⟨a, b, ht, hS⟩ := (Relational.swap12_iff e.pair_injective hs).mp hr
    refine ⟨a, b, e.snd z, hS, ?_⟩
    calc
      z = ops.pair (e.fst z) (e.snd z) := (e.pair_fst_snd z).symm
      _ = ops.pair (ops.pair b a) (e.snd z) := by rw [ht]
  · rintro ⟨a, b, c, hS, rfl⟩
    change rel ops (swap12Object ops X S) (ops.pair b a) c
    rw [rel_swap12 e ex]
    exact (Relational.swap12_iff e.pair_injective hs).mpr ⟨a, b, rfl, hS⟩

theorem swap23_supported (e : QRExtras ops) (ex : ExactLaws ops) (X S : U)
    (hs : Relational.Supported ops.pair (fun a => ops.mem a X) (rel ops S)) :
    Relational.Supported ops.pair (fun a => ops.mem a X)
      (rel ops (swap23Object ops X S)) := by
  intro t b h
  rw [rel_swap23 e ex] at h
  obtain ⟨a, c, ht, hS⟩ := (Relational.swap23_iff e.pair_injective hs).mp h
  obtain ⟨a', b', ha, hb, hc, hab⟩ := hs hS
  obtain ⟨haa, hbb⟩ := e.pair_injective hab
  subst a'
  subst b'
  exact ⟨a, c, ha, hc, hb, ht⟩

theorem cycle_spec (e : QRExtras ops) (ex : ExactLaws ops) (X S z : U)
    (hs : Relational.Supported ops.pair (fun a => ops.mem a X) (rel ops S)) :
    ops.mem z (swap12Object ops X (swap23Object ops X S)) ↔
      ∃ a b c, ops.mem (ops.pair (ops.pair a b) c) S ∧
        z = ops.pair (ops.pair c a) b := by
  rw [swap12_spec e ex X _ z (swap23_supported e ex X S hs)]
  constructor
  · rintro ⟨a, b, c, h, hz⟩
    obtain ⟨u, v, w, hS, heq⟩ := (swap23_spec e ex X S _ hs).mp h
    obtain ⟨hab, hcv⟩ := e.pair_injective heq
    obtain ⟨hau, hbw⟩ := e.pair_injective hab
    refine ⟨u, v, w, hS, ?_⟩
    simpa only [hau, hbw, hcv] using hz
  · rintro ⟨a, b, c, hS, hz⟩
    exact ⟨a, c, b, (swap23_spec e ex X S _ hs).mpr ⟨a, b, c, hS, rfl⟩, hz⟩

theorem global_coordinateSupport {I : Type v} (H : SuccessorHierarchy ops I)
    (hdir : Directed H) {S : U} (hS : Global H S) :
    Global H (coordinateSupport ops S) := by
  exact global_binaryUnion H hdir
    (global_binaryUnion H hdir (global_domain H (global_domain H hS))
      (global_domain H (global_converse H (global_domain H hS))))
    (global_domain H (global_converse H hS))

theorem global_swap23 {I : Type v} (H : SuccessorHierarchy ops I)
    (hdir : Directed H) (i : I) {S : U} (hS : Global H S) :
    Global H (swap23Object ops (H.stage i) S) := by
  have hp : Global H (ops.proj1 (H.stage i)) :=
    ⟨H.succ i, (H.stage_succ i _).mpr RelGenerated.proj1⟩
  have hq : Global H (ops.proj2 (H.stage i)) :=
    ⟨H.succ i, (H.stage_succ i _).mpr RelGenerated.proj2⟩
  exact global_compose H hdir
    (global_converse H (global_intersection H hdir
      (global_compose H hdir hp (global_converse H hp))
      (global_compose H hdir hS (global_converse H hq)))) hq

theorem global_swap12 {I : Type v} (H : SuccessorHierarchy ops I)
    (hdir : Directed H) (i : I) {S : U} (hS : Global H S) :
    Global H (swap12Object ops (H.stage i) S) := by
  have hp : Global H (ops.proj1 (H.stage i)) :=
    ⟨H.succ i, (H.stage_succ i _).mpr RelGenerated.proj1⟩
  have hq : Global H (ops.proj2 (H.stage i)) :=
    ⟨H.succ i, (H.stage_succ i _).mpr RelGenerated.proj2⟩
  exact global_compose H hdir
    (global_converse H (global_intersection H hdir
      (global_compose H hdir hp (global_converse H hq))
      (global_compose H hdir hq (global_converse H hp)))) hS

/-- Explicit closure under the ten operations of Jech's Definition 13.6,
written by their membership specifications with the designated pair coding.
No unspecified predicate called `godelClosed` occurs in this definition. -/
structure Closed (ops : SetOps U) (C : U → Prop) : Prop where
  unorderedPair : ∀ X Y, C X → C Y → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ z = X ∨ z = Y
  product : ∀ X Y, C X → C Y → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ∃ a b, ops.mem a X ∧ ops.mem b Y ∧ z = ops.pair a b
  epsilon : ∀ X Y, C X → C Y → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ∃ a b,
      ops.mem a X ∧ ops.mem b Y ∧ ops.mem a b ∧ z = ops.pair a b
  difference : ∀ X Y, C X → C Y → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ops.mem z X ∧ ¬ ops.mem z Y
  intersection : ∀ X Y, C X → C Y → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ops.mem z X ∧ ops.mem z Y
  unionSet : ∀ X, C X → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ∃ y, ops.mem y X ∧ ops.mem z y
  domain : ∀ X, C X → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ∃ y, ops.mem (ops.pair z y) X
  converse : ∀ X, C X → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ∃ a b, ops.mem (ops.pair a b) X ∧ z = ops.pair b a
  swap23 : ∀ X, C X → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ∃ a b c,
      ops.mem (ops.pair (ops.pair a b) c) X ∧ z = ops.pair (ops.pair a c) b
  cycle : ∀ X, C X → ∃ Z, C Z ∧
    ∀ z, ops.mem z Z ↔ ∃ a b c,
      ops.mem (ops.pair (ops.pair a b) c) X ∧ z = ops.pair (ops.pair c a) b

/-- The complete finite basis is derived from the original hierarchy's
operations, transitivity, and its set-sized stage bounds. -/
theorem global_godel_closed {I : Type v}
    (e : QRExtras ops) (laws : SupportLaws ops) (ex : ExactLaws ops)
    (H : SuccessorHierarchy ops I) (hdir : Directed H)
    (htrans : TransitiveClass ops.mem (Global H))
    (hbound : ∀ A : U, (∀ x, ops.mem x A → Global H x) →
      ∃ i : I, ops.Subset A (H.stage i)) : Closed ops (Global H) where
  unorderedPair := by
    intro X Y hX hY
    refine ⟨ops.binaryUnion (ops.singleton X) (ops.singleton Y),
      global_binaryUnion H hdir (global_singleton H hX) (global_singleton H hY), ?_⟩
    intro z
    rw [ex.binaryUnion_mem, e.mem_singleton, e.mem_singleton]
  product := by
    intro X Y hX hY
    exact ⟨ops.product X Y, global_product H hdir hX hY,
      fun z => ex.product_mem z X Y⟩
  epsilon := by
    intro X Y hX hY
    have hu : Global H (ops.binaryUnion X Y) := global_binaryUnion H hdir hX hY
    obtain ⟨i, hi⟩ := hbound (ops.binaryUnion X Y) (fun _ hz => htrans hu hz)
    have hE : Global H (ops.membershipRel (H.stage i)) :=
      ⟨H.succ i, (H.stage_succ i _).mpr RelGenerated.membershipRel⟩
    refine ⟨ops.intersection (ops.membershipRel (H.stage i)) (ops.product X Y),
      global_intersection H hdir hE (global_product H hdir hX hY), ?_⟩
    intro z
    rw [ex.intersection_mem, ex.product_mem]
    constructor
    · rintro ⟨he, a, b, ha, hb, hz⟩
      rw [hz] at he
      exact ⟨a, b, ha, hb, (ex.membershipRel_mem a b (H.stage i)).mp he |>.2.2, hz⟩
    · rintro ⟨a, b, ha, hb, hab, hz⟩
      refine ⟨?_, a, b, ha, hb, hz⟩
      rw [hz]
      exact (ex.membershipRel_mem a b (H.stage i)).mpr
        ⟨hi a ((ex.binaryUnion_mem a X Y).mpr (Or.inl ha)),
          hi b ((ex.binaryUnion_mem b X Y).mpr (Or.inr hb)), hab⟩
  difference := by
    intro X Y hX hY
    exact ⟨ops.difference X Y, global_difference H hdir hX hY,
      fun z => ex.difference_mem z X Y⟩
  intersection := by
    intro X Y hX hY
    exact ⟨ops.intersection X Y, global_intersection H hdir hX hY,
      fun z => ex.intersection_mem z X Y⟩
  unionSet := by
    intro X hX
    exact ⟨ops.unionSet X, global_unionSet H hX, fun z => e.mem_union X z⟩
  domain := by
    intro X hX
    exact ⟨ops.domain X, global_domain H hX, fun _ => laws.domain_mem⟩
  converse := by
    intro X hX
    refine ⟨ops.converse X, global_converse H hX, ?_⟩
    intro z
    constructor
    · intro hz
      have hp : ops.mem (ops.pair (e.fst z) (e.snd z)) (ops.converse X) := by
        simpa only [e.pair_fst_snd z] using hz
      exact ⟨e.snd z, e.fst z, (e.converse_mem _ _ X).mp hp,
        (e.pair_fst_snd z).symm⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact (e.converse_mem b a X).mpr hab
  swap23 := by
    intro S hS
    have hsup := global_coordinateSupport H hdir hS
    obtain ⟨i, hi⟩ := hbound (coordinateSupport ops S) (fun _ hz => htrans hsup hz)
    have hs : Relational.Supported ops.pair (fun a => ops.mem a (H.stage i))
        (rel ops S) := fun {_ _} h =>
      supported_by_coordinateSupport e laws ex S (H.stage i) hi h
    exact ⟨swap23Object ops (H.stage i) S, global_swap23 H hdir i hS,
      fun z => swap23_spec e ex (H.stage i) S z hs⟩
  cycle := by
    intro S hS
    have hsup := global_coordinateSupport H hdir hS
    obtain ⟨i, hi⟩ := hbound (coordinateSupport ops S) (fun _ hz => htrans hsup hz)
    have hs : Relational.Supported ops.pair (fun a => ops.mem a (H.stage i))
        (rel ops S) := fun {_ _} h =>
      supported_by_coordinateSupport e laws ex S (H.stage i) hi h
    exact ⟨swap12Object ops (H.stage i) (swap23Object ops (H.stage i) S),
      global_swap12 H hdir i (global_swap23 H hdir i hS),
      fun z => cycle_spec e ex (H.stage i) S z hs⟩

/-- The QR hierarchy establishes its own transitivity before the finite
Godel-basis closure theorem is applied. -/
theorem qr_global_godel_closed {I : Type v}
    (e : QRExtras ops) (laws : SupportLaws ops) (ex : ExactLaws ops)
    (H : SuccessorHierarchy ops I) (hI : Nonempty I) (hdir : Directed H)
    (hfinite : ∀ x, e.finite x → Global H x)
    (lt : I → I → Prop) (hwf : WellFounded lt)
    (horigins : EarlierOrigins H lt)
    (hbound : ∀ A : U, (∀ x, ops.mem x A → Global H x) →
      ∃ i : I, ops.Subset A (H.stage i)) : Closed ops (Global H) :=
  global_godel_closed e laws ex H hdir
    (QRCodedHierarchy.global_transitive e laws H hI hdir hfinite lt hwf horigins)
    hbound

end OperationalUniverses.GodelBasis
