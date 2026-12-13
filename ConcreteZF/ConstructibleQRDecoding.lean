import ConcreteZF.ConstructibleQR
import ConcreteZF.ConstructibleLocal
import ConcreteZF.QRDecoding

/-!
# Constructible closure under the QR decoders

Inverse tagging is defined locally over a transitive level containing omega.
The decoder outputs are then bounded using constructibility of their members,
and their explicit local membership formulas place the full output in Def.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler Order

universe u

attribute [local instance] Classical.allZFSetDefinable

theorem constructible_untag {x : ZFSet.{u}} (hx : Constructible x) :
    Constructible (QR.untag x) := by
  obtain ⟨a, hxa, hωa⟩ := constructible_common_stage hx omega_constructible
  refine ⟨succ a, ?_⟩
  rw [L_succ]
  apply (mem_Def_iff_formula (L a) (QR.untag x)).mpr
  refine ⟨1, (fun _ => x), QR.untagBody, (fun _ => hxa), ?_⟩
  intro z
  constructor
  · intro hz
    have hzX := QR.untag_subset_of_transitive (L_transitive a) hxa hz
    exact ⟨hzX, (QR.untagBody_local (L_transitive a) hωa hxa hzX).mpr hz⟩
  · rintro ⟨hzX, hz⟩
    exact (QR.untagBody_local (L_transitive a) hωa hxa hzX).mp hz

theorem constructible_qrFst {x : ZFSet.{u}} (hx : Constructible x) :
    Constructible (QR.fst x) := by
  have hmembers : ∀ z, z ∈ QR.fst x → Constructible z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := ZFSet.mem_image.mp hz
    exact constructible_untag (constructible_transitive hx (ZFSet.mem_sep.mp ht).1)
  apply constructible_of_formula_at_all_large_levels (QR.fst x)
    (fun _ : Fin 1 => x) QR.fstBody hmembers (fun _ => hx)
    ({ZFSet.omega} : ZFSet.{u})
  · intro z hz
    have he := ZFSet.mem_singleton.mp hz
    subst z
    exact omega_constructible
  · intro a hparams hextra z hz
    have hωa : ZFSet.omega ∈ L a := hextra (ZFSet.mem_singleton.mpr rfl)
    exact QR.fstBody_local (L_transitive a) hωa (hparams 0) hz

theorem constructible_qrSnd {x : ZFSet.{u}} (hx : Constructible x) :
    Constructible (QR.snd x) := by
  have hmembers : ∀ z, z ∈ QR.snd x → Constructible z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := ZFSet.mem_image.mp hz
    exact constructible_untag (constructible_transitive hx (ZFSet.mem_sep.mp ht).1)
  apply constructible_of_formula_at_all_large_levels (QR.snd x)
    (fun _ : Fin 1 => x) QR.sndBody hmembers (fun _ => hx)
    ({ZFSet.omega} : ZFSet.{u})
  · intro z hz
    have he := ZFSet.mem_singleton.mp hz
    subst z
    exact omega_constructible
  · intro a hparams hextra z hz
    have hωa : ZFSet.omega ∈ L a := hextra (ZFSet.mem_singleton.mpr rfl)
    exact QR.sndBody_local (L_transitive a) hωa (hparams 0) hz

end OperationalUniverses.ConcreteZF.Constructibility
