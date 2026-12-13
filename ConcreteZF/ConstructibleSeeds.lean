import ConcreteZF.ConstructibleRelationsBase

/-!
# Constructibility of the relational seeds and singleton-image operation

Each result has a finite first-order membership formula interpreted over a
cofinal QR-closed level of the independently defined constructible hierarchy.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler SetOperationDefinability

universe u

attribute [local instance] Classical.allZFSetDefinable

def diagBody : Formula 2 :=
  .existsFirst (.conj (.member 0 2) (pairAt QR.pairGraph 1 0 0))

def intersectionRelBody : Formula 2 :=
  .existsFirst (.existsFirst (.existsFirst
    (.conj (.member 2 4) (.conj (.member 1 4)
      (.conj (.member 0 2) (.conj (.member 0 1) (pairAt QR.pairGraph 3 2 1)))))))

theorem qr_mem_membershipRel (z A : ZFSet.{u}) :
    z ∈ qrPairCoding.membershipRel A ↔
      ∃ a b, a ∈ A ∧ b ∈ A ∧ a ∈ b ∧ z = QR.pair a b := by
  constructor
  · intro hz
    obtain ⟨hp, hm⟩ := ZFSet.mem_sep.mp hz
    obtain ⟨a, b, ha, hb, rfl⟩ := (qrPairCoding.mem_product z A A).mp hp
    exact ⟨a, b, ha, hb, by simpa only [qrPairCoding, QR.fst_pair, QR.snd_pair] using hm, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact (qrPairCoding.pair_mem_membershipRel a b A).mpr ⟨ha, hb, hab⟩

theorem qr_mem_intersectionRel (z A : ZFSet.{u}) :
    z ∈ qrPairCoding.intersectionRel A ↔
      ∃ a b, a ∈ A ∧ b ∈ A ∧ (∃ w, w ∈ a ∧ w ∈ b) ∧ z = QR.pair a b := by
  constructor
  · intro hz
    obtain ⟨hp, hm⟩ := ZFSet.mem_sep.mp hz
    obtain ⟨a, b, ha, hb, rfl⟩ := (qrPairCoding.mem_product z A A).mp hp
    exact ⟨a, b, ha, hb, by simpa only [qrPairCoding, QR.fst_pair, QR.snd_pair] using hm, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    apply ZFSet.mem_sep.mpr
    exact ⟨(qrPairCoding.pair_mem_product a b A A).mpr ⟨ha, hb⟩,
      by simpa only [qrPairCoding, QR.fst_pair, QR.snd_pair] using hab⟩

theorem constructible_diag {A : ZFSet.{u}} (hA : Constructible A) :
    Constructible (qrPairCoding.diag A) := by
  apply constructible_of_qr_local_formula (qrPairCoding.diag A)
    (fun _ : Fin 1 => A) diagBody
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := (qrPairCoding.mem_diag z A).mp hz
    exact constructible_qrPair (constructible_transitive hA ha) (constructible_transitive hA ha)
  · exact fun _ => hA
  · intro X hX hω hc hp z hz
    have hAX := hp 0
    simp only [diagBody, Formula.holds]
    rw [qrPairCoding.mem_diag]
    constructor
    · rintro ⟨a, haX, haA, hpair⟩
      exact ⟨a, haA, (pairAt_local_of_mem hX hω hc 1 0 0 _ hz haX haX).mp hpair⟩
    · rintro ⟨a, haA, heq⟩
      have haX := hX A hAX haA
      exact ⟨a, haX, haA, (pairAt_local_of_mem hX hω hc 1 0 0 _ hz haX haX).mpr heq⟩

theorem constructible_membershipRel {A : ZFSet.{u}} (hA : Constructible A) :
    Constructible (qrPairCoding.membershipRel A) := by
  apply constructible_of_qr_local_formula (qrPairCoding.membershipRel A)
    (fun _ : Fin 1 => A) (membershipBody QR.pairGraph)
  · intro z hz
    obtain ⟨a, b, ha, hb, _, rfl⟩ := (qr_mem_membershipRel z A).mp hz
    exact constructible_qrPair (constructible_transitive hA ha) (constructible_transitive hA hb)
  · exact fun _ => hA
  · intro X hX hω hc hp z hz
    have hAX := hp 0
    simp only [membershipBody, Formula.holds]
    rw [qr_mem_membershipRel]
    constructor
    · rintro ⟨a, haX, b, hbX, haA, hbA, hab, hpair⟩
      exact ⟨a, b, haA, hbA, hab,
        (pairAt_local_of_mem hX hω hc 2 1 0 _ hz haX hbX).mp hpair⟩
    · rintro ⟨a, b, haA, hbA, hab, heq⟩
      have haX := hX A hAX haA
      have hbX := hX A hAX hbA
      exact ⟨a, haX, b, hbX, haA, hbA, hab,
        (pairAt_local_of_mem hX hω hc 2 1 0 _ hz haX hbX).mpr heq⟩

theorem constructible_intersectionRel {A : ZFSet.{u}} (hA : Constructible A) :
    Constructible (qrPairCoding.intersectionRel A) := by
  apply constructible_of_qr_local_formula (qrPairCoding.intersectionRel A)
    (fun _ : Fin 1 => A) intersectionRelBody
  · intro z hz
    obtain ⟨a, b, ha, hb, _, rfl⟩ := (qr_mem_intersectionRel z A).mp hz
    exact constructible_qrPair (constructible_transitive hA ha) (constructible_transitive hA hb)
  · exact fun _ => hA
  · intro X hX hω hc hp z hz
    have hAX := hp 0
    simp only [intersectionRelBody, Formula.holds]
    rw [qr_mem_intersectionRel]
    constructor
    · rintro ⟨a, haX, b, hbX, w, _, haA, hbA, hwa, hwb, hpair⟩
      exact ⟨a, b, haA, hbA, ⟨w, hwa, hwb⟩,
        (pairAt_local_of_mem hX hω hc 3 2 1 _ hz haX hbX).mp hpair⟩
    · rintro ⟨a, b, haA, hbA, ⟨w, hwa, hwb⟩, heq⟩
      have haX := hX A hAX haA
      have hbX := hX A hAX hbA
      have hwX := hX a haX hwa
      exact ⟨a, haX, b, hbX, w, hwX, haA, hbA, hwa, hwb,
        (pairAt_local_of_mem hX hω hc 3 2 1 _ hz haX hbX).mpr heq⟩

theorem constructible_proj1 {A : ZFSet.{u}} (hA : Constructible A) :
    Constructible (qrPairCoding.proj1 A) := by
  apply constructible_of_qr_local_formula (qrPairCoding.proj1 A)
    (fun _ : Fin 1 => A) (proj1Body QR.pairGraph)
  · intro z hz
    obtain ⟨a, b, ha, hb, rfl⟩ := (qrPairCoding.mem_proj1 z A).mp hz
    have hac := constructible_transitive hA ha
    have hbc := constructible_transitive hA hb
    exact constructible_qrPair (constructible_qrPair hac hbc) hac
  · exact fun _ => hA
  · intro X hX hω hc hp z hz
    have hAX := hp 0
    simp only [proj1Body, Formula.holds]
    rw [qrPairCoding.mem_proj1]
    constructor
    · rintro ⟨a, haX, b, hbX, t, htX, haA, hbA, hpair, hzpair⟩
      have ht : t = qrPairCoding.pair a b :=
        (pairAt_local_of_mem hX hω hc 0 2 1 _ htX haX hbX).mp hpair
      have hz' : z = qrPairCoding.pair t a :=
        (pairAt_local_of_mem hX hω hc 3 0 2 _ hz htX haX).mp hzpair
      exact ⟨a, b, haA, hbA, ht ▸ hz'⟩
    · rintro ⟨a, b, haA, hbA, heq⟩
      have haX := hX A hAX haA
      have hbX := hX A hAX hbA
      have htX : QR.pair a b ∈ X := by
        have h := hc.fst_mem z hz
        simpa only [heq, qrPairCoding, QR.fst_pair] using h
      exact ⟨a, haX, b, hbX, QR.pair a b, htX, haA, hbA,
        (pairAt_local_of_mem hX hω hc 0 2 1 _ htX haX hbX).mpr rfl,
        (pairAt_local_of_mem hX hω hc 3 0 2 _ hz htX haX).mpr heq⟩

theorem constructible_proj2 {A : ZFSet.{u}} (hA : Constructible A) :
    Constructible (qrPairCoding.proj2 A) := by
  apply constructible_of_qr_local_formula (qrPairCoding.proj2 A)
    (fun _ : Fin 1 => A) (proj2Body QR.pairGraph)
  · intro z hz
    obtain ⟨a, b, ha, hb, rfl⟩ := (qrPairCoding.mem_proj2 z A).mp hz
    have hac := constructible_transitive hA ha
    have hbc := constructible_transitive hA hb
    exact constructible_qrPair (constructible_qrPair hac hbc) hbc
  · exact fun _ => hA
  · intro X hX hω hc hp z hz
    have hAX := hp 0
    simp only [proj2Body, Formula.holds]
    rw [qrPairCoding.mem_proj2]
    constructor
    · rintro ⟨a, haX, b, hbX, t, htX, haA, hbA, hpair, hzpair⟩
      have ht : t = qrPairCoding.pair a b :=
        (pairAt_local_of_mem hX hω hc 0 2 1 _ htX haX hbX).mp hpair
      have hz' : z = qrPairCoding.pair t b :=
        (pairAt_local_of_mem hX hω hc 3 0 1 _ hz htX hbX).mp hzpair
      exact ⟨a, b, haA, hbA, ht ▸ hz'⟩
    · rintro ⟨a, b, haA, hbA, heq⟩
      have haX := hX A hAX haA
      have hbX := hX A hAX hbA
      have htX : QR.pair a b ∈ X := by
        have h := hc.fst_mem z hz
        simpa only [heq, qrPairCoding, QR.fst_pair] using h
      exact ⟨a, haX, b, hbX, QR.pair a b, htX, haA, hbA,
        (pairAt_local_of_mem hX hω hc 0 2 1 _ htX haX hbX).mpr rfl,
        (pairAt_local_of_mem hX hω hc 3 0 1 _ hz htX hbX).mpr heq⟩

def singletonGraph : Formula 2 := comprehensionGraph (.equal 0 1)

theorem singletonGraph_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    singletonGraph.holds QR.zmem (fun z => z ∈ X) (extend y (fun _ : Fin 1 => x)) ↔
      y = {x} := by
  rw [singletonGraph, LocalFormula.comprehension_holds]
  change (∀ z, z ∈ X → (z ∈ y ↔ z = x)) ↔ y = {x}
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_singleton]
    exact ⟨fun hz => (h z (hX y hy hz)).mp hz,
      fun he => (h z (he.symm ▸ hx)).mpr he⟩
  · rintro rfl z _
    exact ZFSet.mem_singleton

theorem singletonAt_local {X : ZFSet.{u}} (hX : X.IsTransitive)
    {n : Nat} (out input : Fin n) (v : Assignment ZFSet.{u} n)
    (ho : v out ∈ X) (hi : v input ∈ X) :
    (QR.unaryAt singletonGraph out input).holds QR.zmem (fun z => z ∈ X) v ↔
      v out = {v input} := by
  rw [LocalFormula.unaryAt_holds]
  exact singletonGraph_local hX hi ho

def singletonLiftBody : Formula 2 :=
  .existsFirst (.existsFirst (.existsFirst (.existsFirst (.existsFirst
    (.conj (pairAt QR.pairGraph 2 4 3) (.conj (.member 2 6)
      (.conj (QR.unaryAt singletonGraph 1 4)
        (.conj (QR.unaryAt singletonGraph 0 3) (pairAt QR.pairGraph 5 1 0)))))))))

theorem qr_mem_singletonLift (z R : ZFSet.{u}) :
    z ∈ qrPairCoding.singletonLift R ↔
      ∃ a b, QR.pair a b ∈ R ∧ z = QR.pair {a} {b} := by
  constructor
  · intro hz
    obtain ⟨t, ht, rfl⟩ := ZFSet.mem_image.mp hz
    exact ⟨QR.fst t, QR.snd t, by simpa only [QR.pair_fst_snd] using ht, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ZFSet.mem_image.mpr ⟨QR.pair a b, hab,
      by simp only [qrPairCoding, QR.fst_pair, QR.snd_pair]⟩

theorem constructible_singletonLift {R : ZFSet.{u}} (hR : Constructible R) :
    Constructible (qrPairCoding.singletonLift R) := by
  apply constructible_of_qr_local_formula (qrPairCoding.singletonLift R)
    (fun _ : Fin 1 => R) singletonLiftBody
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := ZFSet.mem_image.mp hz
    have htc := constructible_transitive hR ht
    exact constructible_qrPair (constructible_singleton (constructible_qrFst htc))
      (constructible_singleton (constructible_qrSnd htc))
  · exact fun _ => hR
  · intro X hX hω hc hp z hz
    have hRX := hp 0
    simp only [singletonLiftBody, Formula.holds]
    rw [qr_mem_singletonLift]
    constructor
    · rintro ⟨a, haX, b, hbX, t, htX, sa, hsaX, sb, hsbX,
        ht, htR, hsa, hsb, hzpair⟩
      have hteq := (pairAt_local_of_mem hX hω hc 2 4 3 _ htX haX hbX).mp ht
      have hsaeq := (singletonAt_local hX 1 4 _ hsaX haX).mp hsa
      have hsbeq := (singletonAt_local hX 0 3 _ hsbX hbX).mp hsb
      have hzeq := (pairAt_local_of_mem hX hω hc 5 1 0 _ hz hsaX hsbX).mp hzpair
      exact ⟨a, b, hteq ▸ htR, hsaeq ▸ hsbeq ▸ hzeq⟩
    · rintro ⟨a, b, htR, heq⟩
      have htX := hX R hRX htR
      have haX : a ∈ X := by simpa only [QR.fst_pair] using hc.fst_mem (QR.pair a b) htX
      have hbX : b ∈ X := by simpa only [QR.snd_pair] using hc.snd_mem (QR.pair a b) htX
      have hsaX : ({a} : ZFSet.{u}) ∈ X := by
        simpa only [heq, QR.fst_pair] using hc.fst_mem z hz
      have hsbX : ({b} : ZFSet.{u}) ∈ X := by
        simpa only [heq, QR.snd_pair] using hc.snd_mem z hz
      exact ⟨a, haX, b, hbX, QR.pair a b, htX, {a}, hsaX, {b}, hsbX,
        (pairAt_local_of_mem hX hω hc 2 4 3 _ htX haX hbX).mpr rfl, htR,
        (singletonAt_local hX 1 4 _ hsaX haX).mpr rfl,
        (singletonAt_local hX 0 3 _ hsbX hbX).mpr rfl,
        (pairAt_local_of_mem hX hω hc 5 1 0 _ hz hsaX hsbX).mpr heq⟩

end OperationalUniverses.ConcreteZF.Constructibility
