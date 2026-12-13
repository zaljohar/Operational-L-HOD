import ConcreteZF.FiniteTrace
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Set-coded traces for arbitrary finitary inference rules

Rules may have side conditions, so this covers the conditional singleton-
image rule without changing its meaning. A trace is a set of QR pairs of
natural indices and values. Each indexed value is justified by a seed or by
earlier indexed inputs. Functionality is unnecessary: the natural index
alone supplies the well-founded induction proving soundness.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.FiniteTrace

universe u v w

attribute [local instance] Classical.allZFSetDefinable

structure RuleSystem (U : Type u) where
  Symbol : Type v
  arity : Symbol → Nat
  rule : (s : Symbol) → (Fin (arity s) → U) → U → Prop

inductive Derivable {U : Type u} (rules : RuleSystem.{u,v} U) (seed : U → Prop) : U → Prop
  | basic {x} : seed x → Derivable rules seed x
  | step (s : rules.Symbol) (a : Fin (rules.arity s) → U) (x : U) :
      rules.rule s a x → (∀ i, Derivable rules seed (a i)) → Derivable rules seed x

theorem derivable_le {U : Type u} {rules : RuleSystem.{u,v} U} {seed C : U → Prop}
    (hs : ∀ x, seed x → C x)
    (hc : ∀ s a x, (∀ i, C (a i)) → rules.rule s a x → C x) :
    ∀ x, Derivable rules seed x → C x := by
  intro x hx
  induction hx with
  | basic h => exact hs _ h
  | step s a x hr _ ih => exact hc s a x ih hr

def traceStep (rules : RuleSystem.{u+1,v} ZFSet.{u}) (seed : ZFSet.{u} → Prop)
    (T : ZFSet.{u}) (n : Nat) (x : ZFSet.{u}) : Prop :=
  seed x ∨ ∃ (s : rules.Symbol) (a : Fin (rules.arity s) → ZFSet.{u})
    (indices : Fin (rules.arity s) → Nat),
    (∀ i, indices i < n ∧ QR.pair (QR.natSet (indices i)) (a i) ∈ T) ∧ rules.rule s a x

def Valid (rules : RuleSystem.{u+1,v} ZFSet.{u}) (seed : ZFSet.{u} → Prop)
    (T : ZFSet.{u}) : Prop :=
  ∀ n x, QR.pair (QR.natSet n) x ∈ T → traceStep rules seed T n x

theorem traceStep_mono {rules : RuleSystem.{u+1,v} ZFSet.{u}} {seed : ZFSet.{u} → Prop}
    {T U : ZFSet.{u}} (hTU : T ⊆ U) {n : Nat} {x : ZFSet.{u}}
    (h : traceStep rules seed T n x) : traceStep rules seed U n x := by
  rcases h with hseed | ⟨s, a, indices, hprev, hr⟩
  · exact Or.inl hseed
  · exact Or.inr ⟨s, a, indices, fun i => ⟨(hprev i).1, hTU (hprev i).2⟩, hr⟩

theorem valid_finiteUnion {rules : RuleSystem.{u+1,v} ZFSet.{u}} {seed : ZFSet.{u} → Prop}
    {k : Nat} (T : Fin k → ZFSet.{u}) (hT : ∀ i, Valid rules seed (T i)) :
    Valid rules seed (finiteUnion T) := by
  intro n x hx
  obtain ⟨i, hi⟩ := (mem_finiteUnion T _).mp hx
  apply traceStep_mono (T := T i) (h := hT i n x hi)
  intro z hz
  exact (mem_finiteUnion T z).mpr ⟨i, hz⟩

theorem valid_singleton {rules : RuleSystem.{u+1,v} ZFSet.{u}} {seed : ZFSet.{u} → Prop}
    {x : ZFSet.{u}} (hx : seed x) (n : Nat) :
    Valid rules seed ({QR.pair (QR.natSet n) x} : ZFSet.{u}) := by
  intro k y hy
  have hp := QR.pair_injective (ZFSet.mem_singleton.mp hy)
  have hyx : y = x := hp.2
  exact Or.inl (hyx.symm ▸ hx)

theorem valid_insert_rule {rules : RuleSystem.{u+1,v} ZFSet.{u}} {seed : ZFSet.{u} → Prop}
    {T : ZFSet.{u}} (hT : Valid rules seed T) (n : Nat)
    (s : rules.Symbol) (a : Fin (rules.arity s) → ZFSet.{u}) (x : ZFSet.{u})
    (indices : Fin (rules.arity s) → Nat)
    (hprev : ∀ i, indices i < n ∧ QR.pair (QR.natSet (indices i)) (a i) ∈ T)
    (hr : rules.rule s a x) :
    Valid rules seed (insert (QR.pair (QR.natSet n) x) T) := by
  have hsub : T ⊆ insert (QR.pair (QR.natSet n) x) T := by
    intro z hz
    exact ZFSet.mem_insert_iff.mpr (Or.inr hz)
  intro k y hy
  rcases ZFSet.mem_insert_iff.mp hy with heq | hyT
  · obtain ⟨hkn, hyx⟩ := QR.pair_injective heq
    have hkn' : k = n := natSet_injective hkn
    subst k
    subst y
    exact Or.inr ⟨s, a, indices, fun i => ⟨(hprev i).1, hsub (hprev i).2⟩, hr⟩
  · exact traceStep_mono hsub (hT k y hyT)

theorem valid_sound {rules : RuleSystem.{u+1,v} ZFSet.{u}} {seed : ZFSet.{u} → Prop}
    {T : ZFSet.{u}} (hT : Valid rules seed T) (n : Nat) (x : ZFSet.{u})
    (hx : QR.pair (QR.natSet n) x ∈ T) : Derivable rules seed x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rcases hT n x hx with hseed | ⟨s, a, indices, hprev, hr⟩
    · exact .basic hseed
    · exact .step s a x hr (fun i => ih (indices i) (hprev i).1 (a i) (hprev i).2)

def HasTrace (C : ZFSet.{u} → Prop) (rules : RuleSystem.{u+1,v} ZFSet.{u})
    (seed : ZFSet.{u} → Prop) (x : ZFSet.{u}) : Prop :=
  ∃ (T : ZFSet.{u}) (n : Nat), C T ∧ Valid rules seed T ∧ QR.pair (QR.natSet n) x ∈ T

theorem hasTrace_sound {C : ZFSet.{u} → Prop} {rules : RuleSystem.{u+1,v} ZFSet.{u}}
    {seed : ZFSet.{u} → Prop} {x : ZFSet.{u}} (hx : HasTrace C rules seed x) :
    Derivable rules seed x := by
  obtain ⟨T, n, _, hT, hx⟩ := hx
  exact valid_sound hT n x hx

/-- A derivation has an actual set-coded trace in every class closed under
finite-set formation, unions, QR pairing, and the displayed inference rules.
This constructs the witness; no trace existence theorem is a hypothesis. -/
theorem derivable_hasTrace {C : ZFSet.{u} → Prop} {rules : RuleSystem.{u+1,v} ZFSet.{u}}
    {seed : ZFSet.{u} → Prop}
    (hempty : C ∅) (hinsert : ∀ x A, C x → C A → C (insert x A))
    (hunion : ∀ A, C A → C (ZFSet.sUnion A : ZFSet))
    (hnat : ∀ n, C (QR.natSet n))
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    (hseed : ∀ x, seed x → C x)
    (hclosed : ∀ s a x, (∀ i, C (a i)) → rules.rule s a x → C x)
    {x : ZFSet.{u}} (hx : Derivable rules seed x) : HasTrace C rules seed x := by
  classical
  have hgenerated := derivable_le hseed hclosed
  induction hx with
  | basic hx =>
    refine ⟨{QR.pair (QR.natSet 0) _}, 0, ?_, valid_singleton hx 0, ?_⟩
    · exact hinsert _ ∅ (hpair _ _ (hnat 0) (hseed _ hx)) hempty
    · exact ZFSet.mem_singleton.mpr rfl
  | step s a x hr ha ih =>
    choose T indices hTC hvalid hentry using ih
    let merged := finiteUnion T
    have hmerged : C merged := hunion _ (finiteRange_class hempty hinsert T hTC)
    have hmergedValid : Valid rules seed merged := valid_finiteUnion T hvalid
    let n := (Finset.univ.sup indices) + 1
    have hprev : ∀ i, indices i < n ∧ QR.pair (QR.natSet (indices i)) (a i) ∈ merged := by
      intro i
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)),
        (mem_finiteUnion T _).mpr ⟨i, hentry i⟩⟩
    have hxC : C x := hclosed s a x (fun i => hgenerated (a i) (ha i)) hr
    refine ⟨insert (QR.pair (QR.natSet n) x) merged, n,
      hinsert _ _ (hpair _ _ (hnat n) hxC) hmerged,
      valid_insert_rule hmergedValid n s a x indices hprev hr, ?_⟩
    exact ZFSet.mem_insert _ _

theorem derivable_iff_hasTrace {C : ZFSet.{u} → Prop} {rules : RuleSystem.{u+1,v} ZFSet.{u}}
    {seed : ZFSet.{u} → Prop}
    (hempty : C ∅) (hinsert : ∀ x A, C x → C A → C (insert x A))
    (hunion : ∀ A, C A → C (ZFSet.sUnion A : ZFSet)) (hnat : ∀ n, C (QR.natSet n))
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    (hseed : ∀ x, seed x → C x)
    (hclosed : ∀ s a x, (∀ i, C (a i)) → rules.rule s a x → C x)
    (x : ZFSet.{u}) : Derivable rules seed x ↔ HasTrace C rules seed x :=
  ⟨derivable_hasTrace hempty hinsert hunion hnat hpair hseed hclosed, hasTrace_sound⟩

end OperationalUniverses.ConcreteZF.FiniteTrace
