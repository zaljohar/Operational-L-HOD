import ConcreteZF.CodedTruthGraphs
import ConcreteZF.CodedTruthDerivation

/-!
# A uniform first-order predicate for atomic truth-set states

The finite arity and coordinate indices are quantified as actual natural
ordinals. The state is the QR pair of the arity with the corresponding
atomic truth set. No quantification over Lean formulas occurs in this
first-order seed predicate.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.CodedTruthSeedFormula

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure QR
open FiniteTrace FiniteAssignments CodedTruthSets CodedTruthGraphs CodedTruthDerivation

universe u

def atomAt (member : Bool) {m : Nat} (out arity domain left right : Fin m) : Formula m :=
  rename (Fin.cases out (Fin.cases arity (Fin.cases domain
    (Fin.cases left (fun _ => right))))) (atomStepGraph member)

theorem atomAt_relational (member : Bool) {m n : Nat}
    (out arity domain left right : Fin m) (v : Assignment ZFSet.{u} m)
    (i j : Fin n) (hk : v arity = natSet n)
    (hi : v left = natSet i.val) (hj : v right = natSet j.val)
    (ho : RelationalUniverse (v out)) (hA : RelationalUniverse (v domain)) :
    (atomAt member out arity domain left right).holds QR.zmem RelationalUniverse v ↔
      v out = truthSet (v domain) (atomFormula member i j) := by
  rw [atomAt, rename_holds]
  have heq : (fun t => v (Fin.cases out (Fin.cases arity (Fin.cases domain
      (Fin.cases left (fun _ => right)))) t)) =
      extend (v out) (extend (natSet n) (extend (v domain)
        (extend (natSet i.val) (fun _ : Fin 1 => natSet j.val)))) := by
    funext t
    fin_cases t
    · rfl
    · exact hk
    · rfl
    · exact hi
    · exact hj
  rw [heq]
  exact atomStepGraph_relational member (v out) (v domain) ho hA n i j

def falseSeedFormula : Formula 2 :=
  .existsFirst (.existsFirst (.conj (predAt finiteFormula 1)
    (.conj (predAt emptyFormula 0) (pairAt pairGraph 2 1 0))))

def atomicSeedFormula (member : Bool) : Formula 2 :=
  .existsFirst (.existsFirst (.existsFirst (.existsFirst
    (.conj (predAt finiteFormula 3) (.conj (.member 2 3) (.conj (.member 1 3)
      (.conj (atomAt member 0 3 5 2 1) (pairAt pairGraph 4 3 0))))))))

def seedFormula : Formula 2 :=
  orFormula falseSeedFormula (orFormula (atomicSeedFormula false) (atomicSeedFormula true))

theorem falseSeedFormula_relational (A z : ZFSet.{u}) (hz : RelationalUniverse z) :
    falseSeedFormula.holds QR.zmem RelationalUniverse (extend z (fun _ : Fin 1 => A)) ↔
      ∃ n : Nat, z = encode n ∅ := by
  simp only [falseSeedFormula, Formula.holds, LocalFormula.predAt_holds]
  constructor
  · rintro ⟨k, hkC, e, heC, hk, he, hpair⟩
    obtain ⟨n, rfl⟩ := (QR.ClassLocal.finiteFormula_local
      (fun _ hx _ hm => relationalUniverse_transitive hx hm)
      RelationalReflection.omega_mem_relationalUniverse _).mp hk
    have he0 := (QR.ClassLocal.emptyFormula_local
      (fun _ hx _ hm => relationalUniverse_transitive hx hm) (fun _ => e) heC).mp he
    subst e
    exact ⟨n, (pairAt_relational _ _ _ _ hz hkC heC).mp hpair⟩
  · rintro ⟨n, heq⟩
    have hnC : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
    have heC : RelationalUniverse (∅ : ZFSet.{u}) := global_empty qrHierarchy ⟨0⟩
    exact ⟨natSet n, hnC, ∅, heC,
      (QR.ClassLocal.finiteFormula_local (fun _ hx _ hm => relationalUniverse_transitive hx hm)
        RelationalReflection.omega_mem_relationalUniverse _).mpr ⟨n, rfl⟩,
      (QR.ClassLocal.emptyFormula_local (fun _ hx _ hm => relationalUniverse_transitive hx hm)
        (fun _ => ∅) heC).mpr rfl,
      (pairAt_relational _ _ _ _ hz hnC heC).mpr heq⟩

theorem atomicSeedFormula_relational (member : Bool) (A z : ZFSet.{u})
    (hA : RelationalUniverse A) (hz : RelationalUniverse z) :
    (atomicSeedFormula member).holds QR.zmem RelationalUniverse (extend z (fun _ : Fin 1 => A)) ↔
      ∃ (n : Nat) (i j : Fin n), z = state A (atomFormula member i j) := by
  simp only [atomicSeedFormula, Formula.holds, LocalFormula.predAt_holds]
  constructor
  · rintro ⟨k, hkC, i, hiC, j, hjC, T, hTC, hk, hik, hjk, hT, hpair⟩
    obtain ⟨n, rfl⟩ := (QR.ClassLocal.finiteFormula_local
      (fun _ hx _ hm => relationalUniverse_transitive hx hm)
      RelationalReflection.omega_mem_relationalUniverse _).mp hk
    obtain ⟨i', rfl⟩ := (mem_natSet_iff i n).mp hik
    obtain ⟨j', rfl⟩ := (mem_natSet_iff j n).mp hjk
    have hTeq : T = truthSet A (atomFormula member i' j') :=
      (atomAt_relational member 0 3 5 2 1 _ i' j' rfl rfl rfl hTC hA).mp hT
    have hzeq : z = QR.pair (natSet n) T :=
      (pairAt_relational _ _ _ _ hz hkC hTC).mp hpair
    refine ⟨n, i', j', ?_⟩
    simpa only [state, encode, hTeq] using hzeq
  · rintro ⟨n, i, j, heq⟩
    have hnC : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
    have hiC : RelationalUniverse (natSet.{u} i.val) := finite_in_relationalUniverse _ ⟨i.val, rfl⟩
    have hjC : RelationalUniverse (natSet.{u} j.val) := finite_in_relationalUniverse _ ⟨j.val, rfl⟩
    have hTC := atomTruth_relational member A hA i j
    exact ⟨natSet n, hnC, natSet i.val, hiC, natSet j.val, hjC,
      truthSet A (atomFormula member i j), hTC,
      (QR.ClassLocal.finiteFormula_local (fun _ hx _ hm => relationalUniverse_transitive hx hm)
        RelationalReflection.omega_mem_relationalUniverse _).mpr ⟨n, rfl⟩,
      (natSet_mem_natSet i.val n).mpr i.isLt, (natSet_mem_natSet j.val n).mpr j.isLt,
      (atomAt_relational member 0 3 5 2 1 _ i j rfl rfl rfl hTC hA).mpr rfl,
      (pairAt_relational _ _ _ _ hz hnC hTC).mpr heq⟩

theorem seedFormula_relational (A z : ZFSet.{u})
    (hA : RelationalUniverse A) (hz : RelationalUniverse z) :
    seedFormula.holds QR.zmem RelationalUniverse (extend z (fun _ : Fin 1 => A)) ↔ Seed A z := by
  rw [seedFormula, LocalFormula.or_holds, LocalFormula.or_holds,
    falseSeedFormula_relational A z hz, atomicSeedFormula_relational false A z hA hz,
    atomicSeedFormula_relational true A z hA hz]
  constructor
  · rintro (⟨n, hz⟩ | ⟨n, i, j, hz⟩ | ⟨n, i, j, hz⟩)
    · exact ⟨n, Or.inl hz⟩
    · exact ⟨n, Or.inr ⟨false, i, j, hz⟩⟩
    · exact ⟨n, Or.inr ⟨true, i, j, hz⟩⟩
  · rintro ⟨n, hz | ⟨member, i, j, hz⟩⟩
    · exact Or.inl ⟨n, hz⟩
    · cases member with
      | false => exact Or.inr (Or.inl ⟨n, i, j, hz⟩)
      | true => exact Or.inr (Or.inr ⟨n, i, j, hz⟩)

end OperationalUniverses.ConcreteZF.CodedTruthSeedFormula
