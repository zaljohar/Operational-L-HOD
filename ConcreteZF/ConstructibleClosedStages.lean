import ConcreteZF.Constructible

/-!
# Cofinal levels of L closed under specified unary functions

For any small family of unary functions preserving the independently defined
constructible class, there are arbitrarily large limit levels of L closed
under every function of the family. The levels are constructed by actual
set-sized images, ordinal bounds, an omega sequence, and its supremum.
No closed-stage existence or closure-stabilization premise is assumed.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.Constructibility

open Set Order

universe u v

variable {K : Type v} [Small.{u} K]

def unaryImages (f : K → ZFSet.{u} → ZFSet.{u}) (a : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun p : K × (L a) => f p.1 p.2.val)

theorem unaryImages_members_constructible (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    ∀ z, z ∈ unaryImages f a → Constructible z := by
  intro z hz
  obtain ⟨⟨k, x⟩, rfl⟩ := ZFSet.mem_range.mp hz
  exact hf k x.val ⟨a, x.property⟩

def unaryBound (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    Ordinal.{u} :=
  Classical.choose (constructible_stageBounded (unaryImages f a)
    (unaryImages_members_constructible f hf a))

theorem unaryBound_spec (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x))
    (a : Ordinal.{u}) (k : K) {x : ZFSet.{u}} (hx : x ∈ L a) :
    f k x ∈ L (unaryBound f hf a) := by
  apply Classical.choose_spec (constructible_stageBounded (unaryImages f a)
    (unaryImages_members_constructible f hf a))
  exact ZFSet.mem_range.mpr ⟨⟨k, ⟨x, hx⟩⟩, rfl⟩

def unaryNext (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    Ordinal.{u} := succ (max a (unaryBound f hf a))

theorem unaryNext_gt (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    a < unaryNext f hf a :=
  lt_of_le_of_lt (le_max_left _ _) (lt_succ _)

theorem unaryNext_spec (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x))
    (a : Ordinal.{u}) (k : K) {x : ZFSet.{u}} (hx : x ∈ L a) :
    f k x ∈ L (unaryNext f hf a) := by
  apply L_monotone (unaryBound f hf a) (unaryNext f hf a)
    (le_trans (le_max_right _ _) (le_succ _))
  exact unaryBound_spec f hf a k hx

def unaryChain (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    Nat → Ordinal.{u}
  | 0 => a
  | n + 1 => unaryNext f hf (unaryChain f hf a n)

theorem unaryChain_step_lt (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u})
    (n : Nat) : unaryChain f hf a n < unaryChain f hf a (n + 1) :=
  unaryNext_gt f hf _

def unaryClosureLevel (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    Ordinal.{u} := iSup (unaryChain f hf a)

theorem unaryChain_lt_level (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u})
    (n : Nat) : unaryChain f hf a n < unaryClosureLevel f hf a :=
  lt_of_lt_of_le (unaryChain_step_lt f hf a n)
    (Ordinal.le_iSup (unaryChain f hf a) (n + 1))

theorem unaryClosureLevel_gt (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    a < unaryClosureLevel f hf a := unaryChain_lt_level f hf a 0

theorem unaryClosureLevel_isLimit (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    Order.IsSuccLimit (unaryClosureLevel f hf a) := by
  apply Ordinal.isSuccLimit_iff.mpr
  refine ⟨ne_of_gt (lt_of_le_of_lt (bot_le) (unaryClosureLevel_gt f hf a)), ?_⟩
  apply isSuccPrelimit_iff_succ_lt.mpr
  intro b hb
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hb
  exact lt_of_le_of_lt (succ_le_of_lt hn) (unaryChain_lt_level f hf a n)

theorem unaryClosureLevel_closed (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u})
    (k : K) {x : ZFSet.{u}} (hx : x ∈ L (unaryClosureLevel f hf a)) :
    f k x ∈ L (unaryClosureLevel f hf a) := by
  obtain ⟨b, hb, hxb⟩ := (mem_L_limit (unaryClosureLevel f hf a)
    (unaryClosureLevel_isLimit f hf a) x).mp hx
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hb
  have hxn : x ∈ L (unaryChain f hf a n) :=
    L_monotone b (unaryChain f hf a n) (le_of_lt hn) hxb
  have hfx : f k x ∈ L (unaryChain f hf a (n + 1)) :=
    unaryNext_spec f hf (unaryChain f hf a n) k hxn
  exact L_monotone _ _ (Ordinal.le_iSup (unaryChain f hf a) (n + 1)) hfx

/-- Cofinal existence is a proved construction, not an additional
closure assumption about the L hierarchy. -/
theorem exists_unary_closed_L_level (f : K → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ k x, Constructible x → Constructible (f k x)) (a : Ordinal.{u}) :
    ∃ b : Ordinal.{u}, a < b ∧ Order.IsSuccLimit b ∧
      ∀ k x, x ∈ L b → f k x ∈ L b :=
  ⟨unaryClosureLevel f hf a, unaryClosureLevel_gt f hf a,
    unaryClosureLevel_isLimit f hf a, fun k _ hx => unaryClosureLevel_closed f hf a k hx⟩

end OperationalUniverses.ConcreteZF.Constructibility
