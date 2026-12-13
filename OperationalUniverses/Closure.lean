import Std

/-!
Finitary operational closure, with actual finite-arity inference rules.
No arbitrary union of an arbitrary family is an inference rule here.
This module is independent of any unformalized set-theoretic theorem.
-/
namespace OperationalUniverses

universe u v

abbrev ClassOf (U : Type u) := U → Prop

structure Signature (U : Type u) where
  Symbol : Type v
  arity : Symbol → Nat
  eval : (s : Symbol) → (Fin (arity s) → U) → U

def Closed {U : Type u} (sig : Signature.{u,v} U) (P : ClassOf U) : Prop :=
  ∀ (s : sig.Symbol) (a : Fin (sig.arity s) → U),
    (∀ i, P (a i)) → P (sig.eval s a)

inductive Generated {U : Type u} (sig : Signature.{u,v} U)
    (seed : ClassOf U) : U → Prop where
  | basic {x : U} : seed x → Generated sig seed x
  | step (s : sig.Symbol) (a : Fin (sig.arity s) → U) :
      (∀ i, Generated sig seed (a i)) → Generated sig seed (sig.eval s a)

theorem generated_closed {U : Type u} (sig : Signature.{u,v} U)
    (seed : ClassOf U) : Closed sig (Generated sig seed) := by
  intro s a ha
  exact Generated.step s a ha

theorem generated_le {U : Type u} {sig : Signature.{u,v} U}
    {seed P : ClassOf U} (hs : ∀ x, seed x → P x) (hc : Closed sig P) :
    ∀ x, Generated sig seed x → P x := by
  intro x hx
  induction hx with
  | basic h => exact hs _ h
  | step s a _ ih => exact hc s a ih

theorem generated_mono {U : Type u} {sig : Signature.{u,v} U}
    {A B : ClassOf U} (h : ∀ x, A x → B x) :
    ∀ x, Generated sig A x → Generated sig B x := by
  apply generated_le
  · intro x hx
    exact Generated.basic (h x hx)
  · exact generated_closed sig B

theorem generated_idempotent {U : Type u} (sig : Signature.{u,v} U)
    (seed : ClassOf U) (x : U) :
    Generated sig (Generated sig seed) x ↔ Generated sig seed x := by
  constructor
  · exact generated_le (fun _ h => h) (generated_closed sig seed) x
  · exact Generated.basic

/-- A proof that every primitive of one signature can be performed using
the other signature. This is an explicit hypothesis, not a hidden axiom. -/
def Simulates {U : Type u} (target source : Signature.{u,v} U) : Prop :=
  ∀ (P : ClassOf U), Closed target P → Closed source P

theorem generated_simulation {U : Type u}
    {target source : Signature.{u,v} U} (h : Simulates target source)
    (seed : ClassOf U) :
    ∀ x, Generated source seed x → Generated target seed x := by
  apply generated_le
  · intro x hx
    exact Generated.basic hx
  · exact h _ (generated_closed target seed)

theorem generated_eq_of_simulations {U : Type u}
    {s t : Signature.{u,v} U} (hst : Simulates s t) (hts : Simulates t s)
    (seed : ClassOf U) (x : U) :
    Generated s seed x ↔ Generated t seed x :=
  ⟨generated_simulation hts seed x, generated_simulation hst seed x⟩

/-- A closed-class characterization of the least finitary closure. -/
theorem generated_iff_all_closed {U : Type u} (sig : Signature.{u,v} U)
    (seed : ClassOf U) (x : U) :
    Generated sig seed x ↔
      ∀ P : ClassOf U, (∀ y, seed y → P y) → Closed sig P → P x := by
  constructor
  · intro hx P hs hc
    exact generated_le hs hc x hx
  · intro h
    exact h (Generated sig seed) (fun _ hy => Generated.basic hy)
      (generated_closed sig seed)

end OperationalUniverses
