import OperationalUniverses.StageClosure
import OperationalUniverses.Hereditary
import OperationalUniverses.QRCodedHierarchy
import OperationalUniverses.GodelBasis

/-!
# The final constructibility comparison, with its boundary exposed

This is a CONDITIONAL assembly theorem.  `constructible` is supplied by a
set-theory development; this file does not define it to mean the operational
class. The unconditional actual-ZFSet comparison is proved independently in
`ConcreteZF/LComparison.lean`; it does not rely on assuming this interface.

Almost universality from a stage-bounding hypothesis and both conditional
inclusions are proved here.  The
substantial textbook input is recorded in `InnerModelFacts`, and every remaining
obligation is an explicit argument of the endpoint theorem.  Checking this file
must not be described as an unconditional proof of R = L.
-/
namespace OperationalUniverses.LComparison

open StageClosure Hereditary
universe u v

variable {U : Type u} {I : Type v}

def AlmostUniversal (ops : SetOps U) (C : U → Prop) : Prop :=
  ∀ a : U, (∀ x, ops.mem x a → C x) →
    ∃ b : U, C b ∧ ops.Subset a b

/-- The set-sized bound furnished by Replacement in the intended universe.
It is not asserted for every arbitrary `SuccessorHierarchy`. -/
def StageBounded {ops : SetOps U} (H : SuccessorHierarchy ops I) : Prop :=
  ∀ a : U, (∀ x, ops.mem x a → Global H x) →
    ∃ i : I, ops.Subset a (H.stage i)

theorem almostUniversal_of_stageBounded {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (hbound : StageBounded H) :
    AlmostUniversal ops (Global H) := by
  intro a ha
  obtain ⟨i, hi⟩ := hbound a ha
  exact ⟨H.stage i, stage_global H i, hi⟩

/-- Textbook facts that must be instantiated by a genuine set-theory library.
They are ordinary theorem parameters, NOT globally declared axioms. -/
structure InnerModelFacts (ops : SetOps U) where
  constructible : U → Prop
  isInnerModel : (U → Prop) → Prop
  constructible_transitive : TransitiveClass ops.mem constructible
  criterion : ∀ C, TransitiveClass ops.mem C → AlmostUniversal ops C →
    GodelBasis.Closed ops C → isInnerModel C
  minimality : ∀ C, isInnerModel C →
    ∀ x, constructible x → C x

theorem global_subset_constructible_of_stages {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (B : InnerModelFacts ops)
    (stages_constructible : ∀ i, B.constructible (H.stage i)) :
    ∀ x, Global H x → B.constructible x := by
  intro x hx
  obtain ⟨i, hi⟩ := hx
  exact B.constructible_transitive (stages_constructible i) hi

/-- Conditional comparison endpoint.  No hypothesis is the desired equality,
but its nontrivial set-theoretic inputs still require concrete proofs. -/
theorem global_eq_constructible_of_bridges {ops : SetOps U}
    (H : SuccessorHierarchy ops I) (B : InnerModelFacts ops)
    (hbound : StageBounded H)
    (htrans : TransitiveClass ops.mem (Global H))
    (hgodel : GodelBasis.Closed ops (Global H))
    (stages_constructible : ∀ i, B.constructible (H.stage i)) :
    Global H = B.constructible := by
  have hinner : B.isInnerModel (Global H) :=
    B.criterion (Global H) htrans (almostUniversal_of_stageBounded H hbound) hgodel
  funext x
  apply propext
  exact ⟨global_subset_constructible_of_stages H B stages_constructible x,
    B.minimality (Global H) hinner x⟩

/-- The stronger assembly endpoint derives global transitivity from the
verified QR hierarchy argument.  The remaining textbook and concrete-universe
inputs are still explicit: this is not an unconditional concrete L theorem. -/
theorem qr_global_eq_constructible_of_bridges {ops : SetOps U}
    (e : QRCodedHierarchy.QRExtras ops)
    (laws : HierarchyTransitivity.SupportLaws ops)
    (H : SuccessorHierarchy ops I) (hI : Nonempty I) (hdir : Directed H)
    (hfinite : ∀ x, e.finite x → Global H x)
    (lt : I → I → Prop) (hwf : WellFounded lt)
    (horigins : HierarchyTransitivity.EarlierOrigins H lt)
    (B : InnerModelFacts ops) (hbound : StageBounded H)
    (hgodel : GodelBasis.Closed ops (Global H))
    (stages_constructible : ∀ i, B.constructible (H.stage i)) :
    Global H = B.constructible := by
  apply global_eq_constructible_of_bridges H B hbound
    (QRCodedHierarchy.global_transitive e laws H hI hdir hfinite lt hwf horigins)
    hgodel stages_constructible

/-- Generic ten-operation L assembly endpoint. Both transitivity and
closure under the explicitly specified ten-operation basis are proved from
the original hierarchy's operations.  There is no opaque Godel-closure
predicate or assumed Godel-closure proof in its type.

The independent constructible class, the textbook inner-model criterion for
this exact pair coding, its minimality, actual stage bounds, and membership
of the actual stages in that constructible class are still supplied inputs.
-/
theorem jech_qr_global_eq_constructible_of_bridges {ops : SetOps U}
    (e : QRCodedHierarchy.QRExtras ops)
    (laws : HierarchyTransitivity.SupportLaws ops)
    (exactLaws : GodelBasis.ExactLaws ops)
    (H : SuccessorHierarchy ops I) (hI : Nonempty I) (hdir : Directed H)
    (hfinite : ∀ x, e.finite x → Global H x)
    (lt : I → I → Prop) (hwf : WellFounded lt)
    (horigins : HierarchyTransitivity.EarlierOrigins H lt)
    (B : InnerModelFacts ops) (hbound : StageBounded H)
    (stages_constructible : ∀ i, B.constructible (H.stage i)) :
    Global H = B.constructible := by
  have htrans := QRCodedHierarchy.global_transitive
    e laws H hI hdir hfinite lt hwf horigins
  have hgodel := GodelBasis.global_godel_closed e laws exactLaws H hdir htrans hbound
  exact global_eq_constructible_of_bridges H B hbound htrans hgodel stages_constructible

end OperationalUniverses.LComparison
