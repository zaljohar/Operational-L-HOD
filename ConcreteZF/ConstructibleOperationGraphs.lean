import ConcreteZF.ConstructibleClosure
import ConcreteZF.FiniteTrace

/-!
# First-order operation graphs internal to the independently defined L

The local membership formulas are now interpreted in the whole constructible
class. Transitivity and the proved QR decoder closure supply every quantified
witness. Comprehension then yields the graph of each actual operation.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.Constructibility.ClassGraphs

open FormulaCompiler SetOperationDefinability DefinableClosure

universe u

private theorem classTrans (A : ZFSet.{u}) (hA : Constructible A)
    {z : ZFSet.{u}} (hz : z ∈ A) : Constructible z := constructible_transitive hA hz

private theorem fst_mem (z : ZFSet.{u}) (hz : Constructible z) :
    Constructible (QR.fst z) := constructible_qrFst hz

private theorem snd_mem (z : ZFSet.{u}) (hz : Constructible z) :
    Constructible (QR.snd z) := constructible_qrSnd hz

theorem pairAt_class {n : Nat} (out left right : Fin n)
    (v : Assignment ZFSet.{u} n)
    (ho : Constructible (v out)) (hl : Constructible (v left)) (hr : Constructible (v right)) :
    (pairAt QR.pairGraph out left right).holds QR.zmem Constructible v ↔
      v out = QR.pair (v left) (v right) :=
  FiniteTrace.pairAt_class constructible_transitive omega_constructible
    (fun _ _ => constructible_qrPair) out left right v ho hl hr

theorem productBody_local {A B z : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) (hz : Constructible z) :
    (productBody QR.pairGraph).holds QR.zmem Constructible
      (extend z (extend A (fun _ : Fin 1 => B))) ↔
      z ∈ qrPairCoding.product A B := by
  rw [qrPairCoding.mem_product]
  simp only [productBody, Formula.holds]
  constructor
  · rintro ⟨a, haX, b, hbX, haA, hbB, hp⟩
    exact ⟨a, b, haA, hbB,
      (pairAt_class 2 1 0 _ hz haX hbX).mp hp⟩
  · rintro ⟨a, b, haA, hbB, heq⟩
    have haX := classTrans A hA haA
    have hbX := classTrans B hB hbB
    refine ⟨a, haX, b, hbX, haA, hbB, ?_⟩
    exact (pairAt_class 2 1 0 _ hz haX hbX).mpr heq

theorem domainBody_local {A z : ZFSet.{u}}
    (hA : Constructible A) (hz : Constructible z) :
    (domainBody QR.pairGraph).holds QR.zmem Constructible
      (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.domain A := by
  rw [qrPairCoding.mem_domain]
  simp only [domainBody, Formula.holds]
  constructor
  · rintro ⟨b, hbX, t, htX, hp, htA⟩
    have ht : t = qrPairCoding.pair z b :=
      (pairAt_class 0 2 1 _ htX hz hbX).mp hp
    exact ⟨b, ht ▸ htA⟩
  · rintro ⟨b, hab⟩
    have htX := classTrans A hA hab
    have hbX : Constructible b := by
      have h := snd_mem (QR.pair z b) htX
      simpa only [QR.snd_pair] using h
    refine ⟨b, hbX, QR.pair z b, htX, ?_, hab⟩
    exact (pairAt_class 0 2 1 _ htX hz hbX).mpr rfl

theorem converseBody_local {A z : ZFSet.{u}}
    (hA : Constructible A) (hz : Constructible z) :
    (converseBody QR.pairGraph).holds QR.zmem Constructible
      (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.converse A := by
  rw [qrPairCoding.mem_converse]
  simp only [converseBody, Formula.holds]
  constructor
  · rintro ⟨a, haX, b, hbX, t, htX, hp, htA, hq⟩
    have ht : t = qrPairCoding.pair a b :=
      (pairAt_class 0 2 1 _ htX haX hbX).mp hp
    have heq := (pairAt_class 3 1 2 _ hz hbX haX).mp hq
    exact ⟨a, b, ht ▸ htA, heq⟩
  · rintro ⟨a, b, hab, heq⟩
    have htX := classTrans A hA hab
    have haX : Constructible a := by
      have h := fst_mem (QR.pair a b) htX
      simpa only [QR.fst_pair] using h
    have hbX : Constructible b := by
      have h := snd_mem (QR.pair a b) htX
      simpa only [QR.snd_pair] using h
    refine ⟨a, haX, b, hbX, QR.pair a b, htX, ?_, hab, ?_⟩
    · exact (pairAt_class 0 2 1 _ htX haX hbX).mpr rfl
    · exact (pairAt_class 3 1 2 _ hz hbX haX).mpr heq

theorem composeBody_local {A B z : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) (hz : Constructible z) :
    (composeBody QR.pairGraph).holds QR.zmem Constructible
      (extend z (extend A (fun _ : Fin 1 => B))) ↔
      z ∈ qrPairCoding.compose A B := by
  rw [qrPairCoding.mem_compose]
  simp only [composeBody, Formula.holds]
  constructor
  · rintro ⟨a, haX, b, hbX, d, hdX, r, hrX, s, hsX, hp, hq, hrA, hsB, ht⟩
    have hr : r = qrPairCoding.pair a b :=
      (pairAt_class 1 4 3 _ hrX haX hbX).mp hp
    have hs : s = qrPairCoding.pair b d :=
      (pairAt_class 0 3 2 _ hsX hbX hdX).mp hq
    have heq := (pairAt_class 5 4 2 _ hz haX hdX).mp ht
    exact ⟨a, b, d, hr ▸ hrA, hs ▸ hsB, heq⟩
  · rintro ⟨a, b, d, hab, hbd, heq⟩
    have hrX := classTrans A hA hab
    have hsX := classTrans B hB hbd
    have haX : Constructible a := by
      have h := fst_mem (QR.pair a b) hrX
      simpa only [QR.fst_pair] using h
    have hbX : Constructible b := by
      have h := snd_mem (QR.pair a b) hrX
      simpa only [QR.snd_pair] using h
    have hdX : Constructible d := by
      have h := snd_mem (QR.pair b d) hsX
      simpa only [QR.snd_pair] using h
    refine ⟨a, haX, b, hbX, d, hdX, QR.pair a b, hrX, QR.pair b d, hsX,
      ?_, ?_, hab, hbd, ?_⟩
    · exact (pairAt_class 1 4 3 _ hrX haX hbX).mpr rfl
    · exact (pairAt_class 0 3 2 _ hsX hbX hdX).mpr rfl
    · exact (pairAt_class 5 4 2 _ hz haX hdX).mpr heq


theorem diagBody_class {A z : ZFSet.{u}} (hA : Constructible A)
    (hz : Constructible z) :
    diagBody.holds QR.zmem Constructible (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.diag A := by
  have hAX := hA
  simp only [diagBody, Formula.holds]
  rw [qrPairCoding.mem_diag]
  constructor
  · rintro ⟨a, haX, haA, hpair⟩
    exact ⟨a, haA, (pairAt_class 1 0 0 _ hz haX haX).mp hpair⟩
  · rintro ⟨a, haA, heq⟩
    have haX := classTrans A hAX haA
    exact ⟨a, haX, haA, (pairAt_class 1 0 0 _ hz haX haX).mpr heq⟩

theorem membershipRelBody_class {A z : ZFSet.{u}} (hA : Constructible A)
    (hz : Constructible z) :
    (membershipBody QR.pairGraph).holds QR.zmem Constructible (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.membershipRel A := by
  have hAX := hA
  simp only [membershipBody, Formula.holds]
  rw [qr_mem_membershipRel]
  constructor
  · rintro ⟨a, haX, b, hbX, haA, hbA, hab, hpair⟩
    exact ⟨a, b, haA, hbA, hab,
      (pairAt_class 2 1 0 _ hz haX hbX).mp hpair⟩
  · rintro ⟨a, b, haA, hbA, hab, heq⟩
    have haX := classTrans A hAX haA
    have hbX := classTrans A hAX hbA
    exact ⟨a, haX, b, hbX, haA, hbA, hab,
      (pairAt_class 2 1 0 _ hz haX hbX).mpr heq⟩

theorem intersectionRelBody_class {A z : ZFSet.{u}} (hA : Constructible A)
    (hz : Constructible z) :
    intersectionRelBody.holds QR.zmem Constructible (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.intersectionRel A := by
  have hAX := hA
  simp only [intersectionRelBody, Formula.holds]
  rw [qr_mem_intersectionRel]
  constructor
  · rintro ⟨a, haX, b, hbX, w, _, haA, hbA, hwa, hwb, hpair⟩
    exact ⟨a, b, haA, hbA, ⟨w, hwa, hwb⟩,
      (pairAt_class 3 2 1 _ hz haX hbX).mp hpair⟩
  · rintro ⟨a, b, haA, hbA, ⟨w, hwa, hwb⟩, heq⟩
    have haX := classTrans A hAX haA
    have hbX := classTrans A hAX hbA
    have hwX := classTrans a haX hwa
    exact ⟨a, haX, b, hbX, w, hwX, haA, hbA, hwa, hwb,
      (pairAt_class 3 2 1 _ hz haX hbX).mpr heq⟩

theorem proj1Body_class {A z : ZFSet.{u}} (hA : Constructible A)
    (hz : Constructible z) :
    (proj1Body QR.pairGraph).holds QR.zmem Constructible (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.proj1 A := by
  have hAX := hA
  simp only [proj1Body, Formula.holds]
  rw [qrPairCoding.mem_proj1]
  constructor
  · rintro ⟨a, haX, b, hbX, t, htX, haA, hbA, hpair, hzpair⟩
    have ht : t = qrPairCoding.pair a b :=
      (pairAt_class 0 2 1 _ htX haX hbX).mp hpair
    have hz' : z = qrPairCoding.pair t a :=
      (pairAt_class 3 0 2 _ hz htX haX).mp hzpair
    exact ⟨a, b, haA, hbA, ht ▸ hz'⟩
  · rintro ⟨a, b, haA, hbA, heq⟩
    have haX := classTrans A hAX haA
    have hbX := classTrans A hAX hbA
    have htX : Constructible (QR.pair a b) := by
      have h := fst_mem z hz
      simpa only [heq, qrPairCoding, QR.fst_pair] using h
    exact ⟨a, haX, b, hbX, QR.pair a b, htX, haA, hbA,
      (pairAt_class 0 2 1 _ htX haX hbX).mpr rfl,
      (pairAt_class 3 0 2 _ hz htX haX).mpr heq⟩

theorem proj2Body_class {A z : ZFSet.{u}} (hA : Constructible A)
    (hz : Constructible z) :
    (proj2Body QR.pairGraph).holds QR.zmem Constructible (extend z (fun _ : Fin 1 => A)) ↔
      z ∈ qrPairCoding.proj2 A := by
  have hAX := hA
  simp only [proj2Body, Formula.holds]
  rw [qrPairCoding.mem_proj2]
  constructor
  · rintro ⟨a, haX, b, hbX, t, htX, haA, hbA, hpair, hzpair⟩
    have ht : t = qrPairCoding.pair a b :=
      (pairAt_class 0 2 1 _ htX haX hbX).mp hpair
    have hz' : z = qrPairCoding.pair t b :=
      (pairAt_class 3 0 1 _ hz htX hbX).mp hzpair
    exact ⟨a, b, haA, hbA, ht ▸ hz'⟩
  · rintro ⟨a, b, haA, hbA, heq⟩
    have haX := classTrans A hAX haA
    have hbX := classTrans A hAX hbA
    have htX : Constructible (QR.pair a b) := by
      have h := fst_mem z hz
      simpa only [heq, qrPairCoding, QR.fst_pair] using h
    exact ⟨a, haX, b, hbX, QR.pair a b, htX, haA, hbA,
      (pairAt_class 0 2 1 _ htX haX hbX).mpr rfl,
      (pairAt_class 3 0 1 _ hz htX hbX).mpr heq⟩

theorem singletonGraph_class {x y : ZFSet.{u}} (hx : Constructible x) (hy : Constructible y) :
    singletonGraph.holds QR.zmem Constructible (extend y (fun _ : Fin 1 => x)) ↔
      y = {x} := by
  rw [singletonGraph, LocalFormula.comprehension_holds]
  change (∀ z, Constructible z → (z ∈ y ↔ z = x)) ↔ y = {x}
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_singleton]
    exact ⟨fun hz => (h z (classTrans y hy hz)).mp hz,
      fun he => (h z (he.symm ▸ hx)).mpr he⟩
  · rintro rfl z _
    exact ZFSet.mem_singleton

theorem singletonAt_class {n : Nat} (out input : Fin n) (v : Assignment ZFSet.{u} n)
    (ho : Constructible (v out)) (hi : Constructible (v input)) :
    (QR.unaryAt singletonGraph out input).holds QR.zmem Constructible v ↔
      v out = {v input} := by
  rw [LocalFormula.unaryAt_holds]
  exact singletonGraph_class hi ho


theorem singletonLiftBody_class {R z : ZFSet.{u}} (hR : Constructible R)
    (hz : Constructible z) :
    singletonLiftBody.holds QR.zmem Constructible (extend z (fun _ : Fin 1 => R)) ↔
      z ∈ qrPairCoding.singletonLift R := by
  have hRX := hR
  simp only [singletonLiftBody, Formula.holds]
  rw [qr_mem_singletonLift]
  constructor
  · rintro ⟨a, haX, b, hbX, t, htX, sa, hsaX, sb, hsbX,
      ht, htR, hsa, hsb, hzpair⟩
    have hteq := (pairAt_class 2 4 3 _ htX haX hbX).mp ht
    have hsaeq := (singletonAt_class 1 4 _ hsaX haX).mp hsa
    have hsbeq := (singletonAt_class 0 3 _ hsbX hbX).mp hsb
    have hzeq := (pairAt_class 5 1 0 _ hz hsaX hsbX).mp hzpair
    exact ⟨a, b, hteq ▸ htR, hsaeq ▸ hsbeq ▸ hzeq⟩
  · rintro ⟨a, b, htR, heq⟩
    have htX := classTrans R hRX htR
    have haX : Constructible a := by simpa only [QR.fst_pair] using fst_mem (QR.pair a b) htX
    have hbX : Constructible b := by simpa only [QR.snd_pair] using snd_mem (QR.pair a b) htX
    have hsaX : Constructible ({a} : ZFSet.{u}) := by
      simpa only [heq, QR.fst_pair] using fst_mem z hz
    have hsbX : Constructible ({b} : ZFSet.{u}) := by
      simpa only [heq, QR.snd_pair] using snd_mem z hz
    exact ⟨a, haX, b, hbX, QR.pair a b, htX, {a}, hsaX, {b}, hsbX,
      (pairAt_class 2 4 3 _ htX haX hbX).mpr rfl, htR,
      (singletonAt_class 1 4 _ hsaX haX).mpr rfl,
      (singletonAt_class 0 3 _ hsbX hbX).mpr rfl,
      (pairAt_class 5 1 0 _ hz hsaX hsbX).mpr heq⟩

/-! The membership predicates give actual first-order operation graphs. -/

theorem comprehensionGraph_class {n : Nat} (body : Formula (n + 1))
    (a : Assignment ZFSet.{u} n) (Y Z : ZFSet.{u})
    (hY : Constructible Y) (hZ : Constructible Z)
    (hbody : ∀ z, Constructible z →
      (body.holds QR.zmem Constructible (extend z a) ↔ z ∈ Z)) :
    (comprehensionGraph body).holds QR.zmem Constructible (extend Y a) ↔ Y = Z := by
  rw [LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hc := constructible_transitive hY hz
      exact (hbody z hc).mp ((h z hc).mp hz)
    · intro hz
      have hc := constructible_transitive hZ hz
      exact (h z hc).mpr ((hbody z hc).mpr hz)
  · rintro rfl z hz
    exact (hbody z hz).symm

def emptyGraph : Formula 1 := comprehensionGraph .falsum
def binaryUnionGraph : Formula 3 :=
  comprehensionGraph (QR.orFormula (.member 0 1) (.member 0 2))
def interGraph : Formula 3 := comprehensionGraph (.conj (.member 0 1) (.member 0 2))
def diffGraph : Formula 3 := comprehensionGraph (.conj (.member 0 1) (.neg (.member 0 2)))
def unionGraph : Formula 2 := comprehensionGraph unionBody
def productGraph : Formula 3 := comprehensionGraph (productBody QR.pairGraph)
def domainGraph : Formula 2 := comprehensionGraph (domainBody QR.pairGraph)
def converseGraph : Formula 2 := comprehensionGraph (converseBody QR.pairGraph)
def composeGraph : Formula 3 := comprehensionGraph (composeBody QR.pairGraph)
def diagGraph : Formula 2 := comprehensionGraph diagBody
def membershipGraph : Formula 2 := comprehensionGraph (membershipBody QR.pairGraph)
def intersectionRelationGraph : Formula 2 := comprehensionGraph intersectionRelBody
def proj1Graph : Formula 2 := comprehensionGraph (proj1Body QR.pairGraph)
def proj2Graph : Formula 2 := comprehensionGraph (proj2Body QR.pairGraph)
def singletonLiftGraph : Formula 2 := comprehensionGraph singletonLiftBody

theorem emptyGraph_class {Y : ZFSet.{u}} (hY : Constructible Y) :
    emptyGraph.holds QR.zmem Constructible (fun _ => Y) ↔ Y = ∅ := by
  change emptyGraph.holds QR.zmem Constructible
    (extend Y (fun i : Fin 0 => Fin.elim0 i)) ↔ _
  apply comprehensionGraph_class _ _ _ _ hY empty_constructible
  intro z _
  exact ⟨False.elim, fun h => ZFSet.notMem_empty z h⟩

theorem binaryUnionGraph_class {A B Y : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) (hY : Constructible Y) :
    binaryUnionGraph.holds QR.zmem Constructible
      (extend Y (extend A (fun _ : Fin 1 => B))) ↔ Y = A ∪ B := by
  apply comprehensionGraph_class _ _ _ _ hY (constructible_union hA hB)
  intro z _
  rw [LocalFormula.or_holds, ZFSet.mem_union]
  rfl

theorem interGraph_class {A B Y : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) (hY : Constructible Y) :
    interGraph.holds QR.zmem Constructible
      (extend Y (extend A (fun _ : Fin 1 => B))) ↔ Y = A ∩ B := by
  apply comprehensionGraph_class _ _ _ _ hY (constructible_inter hA hB)
  intro z _
  exact ZFSet.mem_inter.symm

theorem diffGraph_class {A B Y : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) (hY : Constructible Y) :
    diffGraph.holds QR.zmem Constructible
      (extend Y (extend A (fun _ : Fin 1 => B))) ↔ Y = A \ B := by
  apply comprehensionGraph_class _ _ _ _ hY (constructible_diff hA hB)
  intro z _
  exact ZFSet.mem_sdiff.symm

theorem unionGraph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    unionGraph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = ZFSet.sUnion A := by
  apply comprehensionGraph_class _ _ _ _ hY (constructible_sUnion hA)
  intro z _
  change (∃ a, Constructible a ∧ a ∈ A ∧ z ∈ a) ↔ z ∈ ZFSet.sUnion A
  rw [ZFSet.mem_sUnion]
  exact ⟨fun ⟨a, _, ha, hz⟩ => ⟨a, ha, hz⟩,
    fun ⟨a, ha, hz⟩ => ⟨a, constructible_transitive hA ha, ha, hz⟩⟩

theorem productGraph_class {A B Y : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) (hY : Constructible Y) :
    productGraph.holds QR.zmem Constructible
      (extend Y (extend A (fun _ : Fin 1 => B))) ↔ Y = qrOps.product A B := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_product hA hB)
    (fun _ hz => productBody_local hA hB hz)

theorem domainGraph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    domainGraph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = qrOps.domain A := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_domain hA)
    (fun _ hz => domainBody_local hA hz)

theorem converseGraph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    converseGraph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = qrOps.converse A := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_converse hA)
    (fun _ hz => converseBody_local hA hz)

theorem composeGraph_class {A B Y : ZFSet.{u}}
    (hA : Constructible A) (hB : Constructible B) (hY : Constructible Y) :
    composeGraph.holds QR.zmem Constructible
      (extend Y (extend A (fun _ : Fin 1 => B))) ↔ Y = qrOps.compose A B := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_compose hA hB)
    (fun _ hz => composeBody_local hA hB hz)

theorem diagGraph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    diagGraph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = qrOps.diag A := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_diag hA)
    (fun _ hz => diagBody_class hA hz)

theorem membershipGraph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    membershipGraph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = qrOps.membershipRel A := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_membershipRel hA)
    (fun _ hz => membershipRelBody_class hA hz)

theorem intersectionRelationGraph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    intersectionRelationGraph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = qrOps.intersectionRel A := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_intersectionRel hA)
    (fun _ hz => intersectionRelBody_class hA hz)

theorem proj1Graph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    proj1Graph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = qrOps.proj1 A := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_proj1 hA)
    (fun _ hz => proj1Body_class hA hz)

theorem proj2Graph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    proj2Graph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = qrOps.proj2 A := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_proj2 hA)
    (fun _ hz => proj2Body_class hA hz)

theorem singletonLiftGraph_class {A Y : ZFSet.{u}}
    (hA : Constructible A) (hY : Constructible Y) :
    singletonLiftGraph.holds QR.zmem Constructible
      (extend Y (fun _ : Fin 1 => A)) ↔ Y = qrOps.singletonLift A := by
  exact comprehensionGraph_class _ _ _ _ hY (constructible_singletonLift hA)
    (fun _ hz => singletonLiftBody_class hA hz)

end OperationalUniverses.ConcreteZF.Constructibility.ClassGraphs
