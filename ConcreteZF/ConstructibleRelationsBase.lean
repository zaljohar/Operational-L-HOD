import ConcreteZF.ConstructibleQRDecoding
import ConcreteZF.ConstructibleClosedStages
import ConcreteZF.OperationalInstance

/-!
# Local domains for constructible relational operations

Cofinally many actual L levels are closed under the two QR tags and both
coordinate decoders. These closures suffice to interpret the pair graph on
the level and to keep coordinates of represented pairs inside the level.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler SetOperationDefinability DefinableClosure

universe u

structure ClosedUnderQR (X : ZFSet.{u}) : Prop where
  tag0_mem : ∀ x, x ∈ X → QR.tag0 x ∈ X
  tag1_mem : ∀ x, x ∈ X → QR.tag1 x ∈ X
  fst_mem : ∀ x, x ∈ X → QR.fst x ∈ X
  snd_mem : ∀ x, x ∈ X → QR.snd x ∈ X

def qrUnary : Fin 4 → ZFSet.{u} → ZFSet.{u} :=
  Fin.cases QR.tag0 (Fin.cases QR.tag1 (Fin.cases QR.fst (fun _ => QR.snd)))

theorem qrUnary_constructible (k : Fin 4) (x : ZFSet.{u})
    (hx : Constructible x) : Constructible (qrUnary k x) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · exact constructible_tag0 hx
  · refine Fin.cases ?_ (fun k => ?_) k
    · exact constructible_tag1 hx
    · refine Fin.cases ?_ (fun _ => ?_) k
      · exact constructible_qrFst hx
      · exact constructible_qrSnd hx

theorem closedUnderQR_cofinal (a : Ordinal.{u}) :
    ∃ b, a ≤ b ∧ ClosedUnderQR (L b) := by
  obtain ⟨b, hab, _, hb⟩ := exists_unary_closed_L_level qrUnary qrUnary_constructible a
  refine ⟨b, le_of_lt hab, ?_⟩
  exact ⟨hb 0, hb 1, hb 2, hb 3⟩

theorem pairAt_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (hc : ClosedUnderQR X)
    {n : Nat} (out left right : Fin n) (v : Assignment ZFSet.{u} n)
    (hv : ∀ i, v i ∈ X) :
    (pairAt QR.pairGraph out left right).holds QR.zmem (fun z => z ∈ X) v ↔
      v out = QR.pair (v left) (v right) := by
  unfold pairAt
  rw [rename_holds]
  have heq : (fun i => v (Fin.cases out (Fin.cases left (fun _ => right)) i)) =
      extend (v out) (extend (v left) (fun _ : Fin 1 => v right)) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [heq]
  exact QR.pairGraph_local_of_tagClosed hX hω hc.tag0_mem hc.tag1_mem
    (hv left) (hv right) (hv out)

theorem pairAt_local_of_mem {X : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (hc : ClosedUnderQR X)
    {n : Nat} (out left right : Fin n) (v : Assignment ZFSet.{u} n)
    (ho : v out ∈ X) (hl : v left ∈ X) (hr : v right ∈ X) :
    (pairAt QR.pairGraph out left right).holds QR.zmem (fun z => z ∈ X) v ↔
      v out = QR.pair (v left) (v right) := by
  unfold pairAt
  rw [rename_holds]
  have heq : (fun i => v (Fin.cases out (Fin.cases left (fun _ => right)) i)) =
      extend (v out) (extend (v left) (fun _ : Fin 1 => v right)) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [heq]
  exact QR.pairGraph_local_of_tagClosed hX hω hc.tag0_mem hc.tag1_mem hl hr ho

theorem extend_mem {X : ZFSet.{u}} {n : Nat} {v : Assignment ZFSet.{u} n}
    {x : ZFSet.{u}} (hx : x ∈ X) (hv : ∀ i, v i ∈ X) :
    ∀ i, extend x v i ∈ X := by
  intro i
  exact Fin.cases hx hv i

/-- Local membership definitions on QR-closed transitive levels suffice for
constructibility, provided the actual output members are constructible. -/
theorem constructible_of_qr_local_formula
    (Y : ZFSet.{u}) {n : Nat} (params : Assignment ZFSet.{u} n)
    (p : Formula (n + 1))
    (hY : ∀ z, z ∈ Y → Constructible z)
    (hparams : ∀ i, Constructible (params i))
    (hspec : ∀ X : ZFSet.{u}, X.IsTransitive → ZFSet.omega ∈ X → ClosedUnderQR X →
      (∀ i, params i ∈ X) → ∀ z, z ∈ X →
        (p.holds QR.zmem (fun x => x ∈ X) (extend z params) ↔ z ∈ Y)) :
    Constructible Y := by
  refine constructible_of_local_formula Y params p hY hparams
    ({ZFSet.omega} : ZFSet.{u}) ?_ (fun a => ClosedUnderQR (L a)) closedUnderQR_cofinal ?_
  · intro z hz
    have he := ZFSet.mem_singleton.mp hz
    subst z
    exact omega_constructible
  · intro a hc hp he z hz
    exact hspec (L a) (L_transitive a) (he (ZFSet.mem_singleton.mpr rfl)) hc hp z hz

end OperationalUniverses.ConcreteZF.Constructibility
