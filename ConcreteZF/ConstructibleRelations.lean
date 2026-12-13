import ConcreteZF.ConstructibleRelationsBase

/-!
# Constructibility of the concrete QR relational operations

Every proof uses an explicit membership formula over a suitably closed actual
L level. The output elements are bounded using the independently proved
constructibility of QR pairs and coordinate decoders.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler SetOperationDefinability

universe u

 theorem productBody_local {X A B z : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (hc : ClosedUnderQR X)
    (hA : A ∈ X) (hB : B ∈ X) (hz : z ∈ X) :
    (productBody QR.pairGraph).holds QR.zmem (fun t => t ∈ X)
      (extend z (extend A (fun _ : Fin 1 => B))) ↔
      z ∈ qrPairCoding.product A B := by
  rw [qrPairCoding.mem_product]
  simp only [productBody, Formula.holds]
  constructor
  · rintro ⟨a, haX, b, hbX, haA, hbB, hp⟩
    exact ⟨a, b, haA, hbB,
      (pairAt_local_of_mem hX hω hc 2 1 0 _ hz haX hbX).mp hp⟩
  · rintro ⟨a, b, haA, hbB, heq⟩
    have haX := hX A hA haA
    have hbX := hX B hB hbB
    refine ⟨a, haX, b, hbX, haA, hbB, ?_⟩
    exact (pairAt_local_of_mem hX hω hc 2 1 0 _ hz haX hbX).mpr heq

 theorem constructible_product {A B : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) :
    Constructible (qrPairCoding.product A B) := by
  refine constructible_of_qr_local_formula (qrPairCoding.product A B)
    (extend A (fun _ : Fin 1 => B)) (productBody QR.pairGraph) ?_ ?_ ?_
  · intro z hz
    obtain ⟨a, b, ha, hb, rfl⟩ := (qrPairCoding.mem_product z A B).mp hz
    exact constructible_qrPair (constructible_transitive hA ha) (constructible_transitive hB hb)
  · intro i
    exact Fin.cases hA (fun _ => hB) i
  · intro X hX hω hc hp z hz
    exact productBody_local hX hω hc (hp 0) (hp 1) hz

 theorem domainBody_local {X A z : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (hc : ClosedUnderQR X)
    (hA : A ∈ X) (hz : z ∈ X) :
    (domainBody QR.pairGraph).holds QR.zmem (fun t => t ∈ X)
      (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.domain A := by
  rw [qrPairCoding.mem_domain]
  simp only [domainBody, Formula.holds]
  constructor
  · rintro ⟨b, hbX, t, htX, hp, htA⟩
    have ht : t = qrPairCoding.pair z b :=
      (pairAt_local_of_mem hX hω hc 0 2 1 _ htX hz hbX).mp hp
    exact ⟨b, ht ▸ htA⟩
  · rintro ⟨b, hab⟩
    have htX := hX A hA hab
    have hbX : b ∈ X := by
      have h := hc.snd_mem (QR.pair z b) htX
      simpa only [QR.snd_pair] using h
    refine ⟨b, hbX, QR.pair z b, htX, ?_, hab⟩
    exact (pairAt_local_of_mem hX hω hc 0 2 1 _ htX hz hbX).mpr rfl

 theorem constructible_domain {A : ZFSet.{u}} (hA : Constructible A) :
    Constructible (qrPairCoding.domain A) := by
  refine constructible_of_qr_local_formula (qrPairCoding.domain A)
    (fun _ : Fin 1 => A) (domainBody QR.pairGraph) ?_ (fun _ => hA) ?_
  · intro z hz
    obtain ⟨b, hb⟩ := (qrPairCoding.mem_domain z A).mp hz
    have h := constructible_qrFst (constructible_transitive hA hb)
    simpa only [qrPairCoding, QR.fst_pair] using h
  · intro X hX hω hc hp z hz
    exact domainBody_local hX hω hc (hp 0) hz

 theorem converseBody_local {X A z : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (hc : ClosedUnderQR X)
    (hA : A ∈ X) (hz : z ∈ X) :
    (converseBody QR.pairGraph).holds QR.zmem (fun t => t ∈ X)
      (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.converse A := by
  rw [qrPairCoding.mem_converse]
  simp only [converseBody, Formula.holds]
  constructor
  · rintro ⟨a, haX, b, hbX, t, htX, hp, htA, hq⟩
    have ht : t = qrPairCoding.pair a b :=
      (pairAt_local_of_mem hX hω hc 0 2 1 _ htX haX hbX).mp hp
    have heq := (pairAt_local_of_mem hX hω hc 3 1 2 _ hz hbX haX).mp hq
    exact ⟨a, b, ht ▸ htA, heq⟩
  · rintro ⟨a, b, hab, heq⟩
    have htX := hX A hA hab
    have haX : a ∈ X := by
      have h := hc.fst_mem (QR.pair a b) htX
      simpa only [QR.fst_pair] using h
    have hbX : b ∈ X := by
      have h := hc.snd_mem (QR.pair a b) htX
      simpa only [QR.snd_pair] using h
    refine ⟨a, haX, b, hbX, QR.pair a b, htX, ?_, hab, ?_⟩
    · exact (pairAt_local_of_mem hX hω hc 0 2 1 _ htX haX hbX).mpr rfl
    · exact (pairAt_local_of_mem hX hω hc 3 1 2 _ hz hbX haX).mpr heq

 theorem constructible_converse {A : ZFSet.{u}} (hA : Constructible A) :
    Constructible (qrPairCoding.converse A) := by
  refine constructible_of_qr_local_formula (qrPairCoding.converse A)
    (fun _ : Fin 1 => A) (converseBody QR.pairGraph) ?_ (fun _ => hA) ?_
  · intro z hz
    obtain ⟨a, b, hab, rfl⟩ := (qrPairCoding.mem_converse z A).mp hz
    have ht := constructible_transitive hA hab
    have ha : Constructible a := by
      simpa only [qrPairCoding, QR.fst_pair] using constructible_qrFst ht
    have hb : Constructible b := by
      simpa only [qrPairCoding, QR.snd_pair] using constructible_qrSnd ht
    exact constructible_qrPair hb ha
  · intro X hX hω hc hp z hz
    exact converseBody_local hX hω hc (hp 0) hz

 theorem composeBody_local {X A B z : ZFSet.{u}} (hX : X.IsTransitive)
    (hω : ZFSet.omega ∈ X) (hc : ClosedUnderQR X)
    (hA : A ∈ X) (hB : B ∈ X) (hz : z ∈ X) :
    (composeBody QR.pairGraph).holds QR.zmem (fun t => t ∈ X)
      (extend z (extend A (fun _ : Fin 1 => B))) ↔
      z ∈ qrPairCoding.compose A B := by
  rw [qrPairCoding.mem_compose]
  simp only [composeBody, Formula.holds]
  constructor
  · rintro ⟨a, haX, b, hbX, d, hdX, r, hrX, s, hsX, hp, hq, hrA, hsB, ht⟩
    have hr : r = qrPairCoding.pair a b :=
      (pairAt_local_of_mem hX hω hc 1 4 3 _ hrX haX hbX).mp hp
    have hs : s = qrPairCoding.pair b d :=
      (pairAt_local_of_mem hX hω hc 0 3 2 _ hsX hbX hdX).mp hq
    have heq := (pairAt_local_of_mem hX hω hc 5 4 2 _ hz haX hdX).mp ht
    exact ⟨a, b, d, hr ▸ hrA, hs ▸ hsB, heq⟩
  · rintro ⟨a, b, d, hab, hbd, heq⟩
    have hrX := hX A hA hab
    have hsX := hX B hB hbd
    have haX : a ∈ X := by
      have h := hc.fst_mem (QR.pair a b) hrX
      simpa only [QR.fst_pair] using h
    have hbX : b ∈ X := by
      have h := hc.snd_mem (QR.pair a b) hrX
      simpa only [QR.snd_pair] using h
    have hdX : d ∈ X := by
      have h := hc.snd_mem (QR.pair b d) hsX
      simpa only [QR.snd_pair] using h
    refine ⟨a, haX, b, hbX, d, hdX, QR.pair a b, hrX, QR.pair b d, hsX,
      ?_, ?_, hab, hbd, ?_⟩
    · exact (pairAt_local_of_mem hX hω hc 1 4 3 _ hrX haX hbX).mpr rfl
    · exact (pairAt_local_of_mem hX hω hc 0 3 2 _ hsX hbX hdX).mpr rfl
    · exact (pairAt_local_of_mem hX hω hc 5 4 2 _ hz haX hdX).mpr heq

 theorem constructible_compose {A B : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) :
    Constructible (qrPairCoding.compose A B) := by
  refine constructible_of_qr_local_formula (qrPairCoding.compose A B)
    (extend A (fun _ : Fin 1 => B)) (composeBody QR.pairGraph) ?_ ?_ ?_
  · intro z hz
    obtain ⟨a, b, d, hab, hbd, rfl⟩ := (qrPairCoding.mem_compose z A B).mp hz
    have ha : Constructible a := by
      simpa only [qrPairCoding, QR.fst_pair] using
        constructible_qrFst (constructible_transitive hA hab)
    have hd : Constructible d := by
      simpa only [qrPairCoding, QR.snd_pair] using
        constructible_qrSnd (constructible_transitive hB hbd)
    exact constructible_qrPair ha hd
  · intro i
    exact Fin.cases hA (fun _ => hB) i
  · intro X hX hω hc hp z hz
    exact composeBody_local hX hω hc (hp 0) (hp 1) hz

end OperationalUniverses.ConcreteZF.Constructibility
