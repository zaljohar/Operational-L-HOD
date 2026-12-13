import ConcreteZF.CodedTruthDerivation
import ConcreteZF.CodedTruthGraphs

/-!
# Uniform first-order graphs of the truth-set inference rules

The free variables of each rule graph are its output, the finitely many
input states, and the common domain A. Natural-number arities and truth-set
values are decoded from genuine QR state objects inside the relational class.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.CodedTruthRuleGraphs

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure
open FiniteTrace FiniteAssignments CodedTruthSets CodedExistential CodedTruthDerivation
open CodedTruthGraphs

universe u

 def ternaryAt (p : Formula 3) {n : Nat} (i j k : Fin n) : Formula n :=
  rename (Fin.cases i (Fin.cases j (fun _ => k))) p

 theorem ternaryAt_holds {n : Nat} (p : Formula 3) (i j k : Fin n)
    (a : Assignment ZFSet.{u} n) :
    (ternaryAt p i j k).holds QR.zmem RelationalUniverse a ↔
      p.holds QR.zmem RelationalUniverse (extend (a i) (extend (a j) (fun _ : Fin 1 => a k))) := by
  rw [ternaryAt, rename_holds]
  have h : (fun q => a (Fin.cases i (Fin.cases j (fun _ => k)) q)) =
      extend (a i) (extend (a j) (fun _ : Fin 1 => a k)) := by
    funext q
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) q
  rw [h]

 def quaternaryAt (p : Formula 4) {n : Nat} (i j k l : Fin n) : Formula n :=
  rename (Fin.cases i (Fin.cases j (Fin.cases k (fun _ => l)))) p

 theorem quaternaryAt_holds {n : Nat} (p : Formula 4) (i j k l : Fin n)
    (a : Assignment ZFSet.{u} n) :
    (quaternaryAt p i j k l).holds QR.zmem RelationalUniverse a ↔
      p.holds QR.zmem RelationalUniverse
        (extend (a i) (extend (a j) (extend (a k) (fun _ : Fin 1 => a l)))) := by
  rw [quaternaryAt, rename_holds]
  have h : (fun q => a (Fin.cases i (Fin.cases j (Fin.cases k (fun _ => l))) q)) =
      extend (a i) (extend (a j) (extend (a k) (fun _ : Fin 1 => a l))) := by
    funext q
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) q
  rw [h]

 def conjunctionRuleGraph : Formula 4 :=
  .existsFirst (.existsFirst (.existsFirst (.existsFirst
    (.conj (QR.predAt QR.finiteFormula 3)
      (.conj (pairAt QR.pairGraph 5 3 2)
        (.conj (pairAt QR.pairGraph 6 3 1)
          (.conj (pairAt QR.pairGraph 4 3 0) (ternaryAt intersectionGraph 0 2 1))))))))

 def negationRuleGraph : Formula 3 :=
  .existsFirst (.existsFirst (.existsFirst
    (.conj (QR.predAt QR.finiteFormula 2)
      (.conj (pairAt QR.pairGraph 4 2 1)
        (.conj (pairAt QR.pairGraph 3 2 0) (quaternaryAt complementGraph 0 2 5 1))))))

 def existentialRuleGraph : Formula 3 :=
  .existsFirst (.existsFirst (.existsFirst (.existsFirst
    (.conj (QR.predAt QR.finiteFormula 3)
      (.conj (QR.unaryAt QR.successorGraph 2 3)
        (.conj (pairAt QR.pairGraph 5 2 1)
          (.conj (pairAt QR.pairGraph 4 3 0)
            (quaternaryAt projectionStepGraph 0 6 3 1))))))))

 theorem decode_relational {n : Nat} {S z : ZFSet.{u}}
    (hz : RelationalUniverse z) (he : z = encode n S) : RelationalUniverse S := by
  have h := QRCodedHierarchy.global_snd qrExtras qrPairCoding.supportLaws qrHierarchy hz
  simpa only [he, encode, qrExtras, QR.snd_pair] using! h

 theorem conjunctionRuleGraph_correct (A z a b : ZFSet.{u})
    (hz : RelationalUniverse z) (ha : RelationalUniverse a) (hb : RelationalUniverse b) :
    conjunctionRuleGraph.holds QR.zmem RelationalUniverse
      (extend z (extend a (extend b (fun _ : Fin 1 => A)))) ↔
      Rule A .conjunction (extend a (fun _ : Fin 1 => b)) z := by
  simp only [conjunctionRuleGraph, Formula.holds, LocalFormula.predAt_holds,
    ternaryAt_holds]
  constructor
  · rintro ⟨k, hk, S, hS, T, hT, U, hU, hf, hpa, hpb, hpz, hi⟩
    obtain ⟨n, rfl⟩ := (QR.ClassLocal.finiteFormula_local
      (fun _ hx _ hy => relationalUniverse_transitive hx hy)
      RelationalReflection.omega_mem_relationalUniverse _).mp hf
    have hea : a = encode n S := (pairAt_relational 5 3 2 _ ha hk hS).mp hpa
    have heb : b = encode n T := (pairAt_relational 6 3 1 _ hb hk hT).mp hpb
    have hez : z = encode n U := (pairAt_relational 4 3 0 _ hz hk hU).mp hpz
    have heU : U = S ∩ T := (intersectionGraph_relational U S T hU hS hT).mp hi
    exact ⟨n, S, T, hea, heb, heU ▸ hez⟩
  · rintro ⟨n, S, T, hea, heb, hez⟩
    have hn : RelationalUniverse (QR.natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
    have hS := decode_relational ha hea
    have hT := decode_relational hb heb
    have hU : RelationalUniverse (S ∩ T) :=
      global_intersection qrHierarchy (hierarchy_directed qrOps rfl) hS hT
    refine ⟨QR.natSet n, hn, S, hS, T, hT, S ∩ T, hU, ?_, ?_, ?_, ?_, ?_⟩
    · exact (QR.ClassLocal.finiteFormula_local
        (fun _ hx _ hy => relationalUniverse_transitive hx hy)
        RelationalReflection.omega_mem_relationalUniverse _).mpr ⟨n, rfl⟩
    · exact (pairAt_relational 5 3 2 _ ha hn hS).mpr hea
    · exact (pairAt_relational 6 3 1 _ hb hn hT).mpr heb
    · exact (pairAt_relational 4 3 0 _ hz hn hU).mpr hez
    · exact (intersectionGraph_relational (S ∩ T) S T hU hS hT).mpr rfl

 theorem negationRuleGraph_correct (A z a : ZFSet.{u})
    (hA : RelationalUniverse A) (hz : RelationalUniverse z) (ha : RelationalUniverse a) :
    negationRuleGraph.holds QR.zmem RelationalUniverse
      (extend z (extend a (fun _ : Fin 1 => A))) ↔
      Rule A .negation (fun _ : Fin 1 => a) z := by
  simp only [negationRuleGraph, Formula.holds, LocalFormula.predAt_holds,
    quaternaryAt_holds]
  constructor
  · rintro ⟨k, hk, S, hS, U, hU, hf, hpa, hpz, hi⟩
    obtain ⟨n, rfl⟩ := (QR.ClassLocal.finiteFormula_local
      (fun _ hx _ hy => relationalUniverse_transitive hx hy)
      RelationalReflection.omega_mem_relationalUniverse _).mp hf
    have hea : a = encode n S := (pairAt_relational 4 2 1 _ ha hk hS).mp hpa
    have hez : z = encode n U := (pairAt_relational 3 2 0 _ hz hk hU).mp hpz
    have heU : U = assignmentSpace A n \ S :=
      (complementGraph_relational U A hU hA n S hS).mp hi
    exact ⟨n, S, hea, heU ▸ hez⟩
  · rintro ⟨n, S, hea, hez⟩
    have hn : RelationalUniverse (QR.natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
    have hS := decode_relational ha hea
    have hU : RelationalUniverse (assignmentSpace A n \ S) :=
      global_difference qrHierarchy (hierarchy_directed qrOps rfl)
        (assignmentSpace_relational A hA n) hS
    refine ⟨QR.natSet n, hn, S, hS, assignmentSpace A n \ S, hU, ?_, ?_, ?_, ?_⟩
    · exact (QR.ClassLocal.finiteFormula_local
        (fun _ hx _ hy => relationalUniverse_transitive hx hy)
        RelationalReflection.omega_mem_relationalUniverse _).mpr ⟨n, rfl⟩
    · exact (pairAt_relational 4 2 1 _ ha hn hS).mpr hea
    · exact (pairAt_relational 3 2 0 _ hz hn hU).mpr hez
    · exact (complementGraph_relational _ A hU hA n S hS).mpr rfl

 theorem existentialRuleGraph_correct (A z a : ZFSet.{u})
    (hA : RelationalUniverse A) (hz : RelationalUniverse z) (ha : RelationalUniverse a) :
    existentialRuleGraph.holds QR.zmem RelationalUniverse
      (extend z (extend a (fun _ : Fin 1 => A))) ↔
      Rule A .existential (fun _ : Fin 1 => a) z := by
  simp only [existentialRuleGraph, Formula.holds, LocalFormula.predAt_holds,
    LocalFormula.unaryAt_holds, quaternaryAt_holds]
  constructor
  · rintro ⟨k, hk, m, hm, S, hS, U, hU, hf, hsucc, hpa, hpz, hi⟩
    obtain ⟨n, rfl⟩ := (QR.ClassLocal.finiteFormula_local
      (fun _ hx _ hy => relationalUniverse_transitive hx hy)
      RelationalReflection.omega_mem_relationalUniverse _).mp hf
    have hem := (QR.ClassLocal.successorGraph_local
      (fun _ hx _ hy => relationalUniverse_transitive hx hy) hk hm).mp hsucc
    change m = QR.natSet (n + 1) at hem
    subst m
    have hea : a = encode (n + 1) S := (pairAt_relational 5 2 1 _ ha hm hS).mp hpa
    have hez : z = encode n U := (pairAt_relational 4 3 0 _ hz hk hU).mp hpz
    have heU : U = projectionSet A n S :=
      (projectionStepGraph_relational U A hU hA n S hS).mp hi
    exact ⟨n, S, hea, heU ▸ hez⟩
  · rintro ⟨n, S, hea, hez⟩
    have hn : RelationalUniverse (QR.natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
    have hm : RelationalUniverse (QR.natSet.{u} (n + 1)) := finite_in_relationalUniverse _ ⟨n + 1, rfl⟩
    have hS := decode_relational ha hea
    have hU := projectionSet_relational A hA n S hS
    refine ⟨QR.natSet n, hn, QR.natSet (n + 1), hm, S, hS, projectionSet A n S, hU,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (QR.ClassLocal.finiteFormula_local
        (fun _ hx _ hy => relationalUniverse_transitive hx hy)
        RelationalReflection.omega_mem_relationalUniverse _).mpr ⟨n, rfl⟩
    · exact (QR.ClassLocal.successorGraph_local
        (fun _ hx _ hy => relationalUniverse_transitive hx hy) hn hm).mpr rfl
    · exact (pairAt_relational 5 2 1 _ ha hm hS).mpr hea
    · exact (pairAt_relational 4 3 0 _ hz hn hU).mpr hez
    · exact (projectionStepGraph_relational _ A hU hA n S hS).mpr rfl

 def ruleGraphs : (s : Symbol) → Formula (arity s + 2)
  | .conjunction => conjunctionRuleGraph
  | .negation => negationRuleGraph
  | .existential => existentialRuleGraph

 theorem graphAssignment_two (a : Assignment ZFSet.{u} 2) (z A : ZFSet.{u}) :
    graphAssignment a z A = extend z (extend (a 0) (extend (a 1) (fun _ : Fin 1 => A))) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [graphAssignment, Fin.lastCases_last]
    rfl
  · simp only [graphAssignment, Fin.lastCases_castSucc]
    fin_cases j <;> rfl

 theorem graphAssignment_one (a : Assignment ZFSet.{u} 1) (z A : ZFSet.{u}) :
    graphAssignment a z A = extend z (extend (a 0) (fun _ : Fin 1 => A)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [graphAssignment, Fin.lastCases_last]
    rfl
  · simp only [graphAssignment, Fin.lastCases_castSucc]
    fin_cases j <;> rfl

 theorem ruleGraphs_correct (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (s : Symbol) (a : Assignment ZFSet.{u} (arity s)) (z : ZFSet.{u})
    (ha : ∀ i, RelationalUniverse (a i)) (hz : RelationalUniverse z) :
    (ruleGraphs s).holds QR.zmem RelationalUniverse (graphAssignment a z A) ↔ Rule A s a z := by
  cases s with
  | conjunction =>
    rw [ruleGraphs, graphAssignment_two]
    exact conjunctionRuleGraph_correct A z (a 0) (a 1) hz (ha 0) (ha 1)
  | negation =>
    rw [ruleGraphs, graphAssignment_one]
    exact negationRuleGraph_correct A z (a 0) hA hz (ha 0)
  | existential =>
    rw [ruleGraphs, graphAssignment_one]
    exact existentialRuleGraph_correct A z (a 0) hA hz (ha 0)

 theorem ruleGraphs_relational (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (s : Symbol) (a : Assignment ZFSet.{u} (arity s)) (z : ZFSet.{u})
    (ha : ∀ i, RelationalUniverse (a i)) (hz : RelationalUniverse z) :
    (ruleGraphs s).holds QR.zmem RelationalUniverse (graphAssignment a z A) ↔ Rule A s a z :=
  ruleGraphs_correct A hA s a z ha hz

end OperationalUniverses.ConcreteZF.CodedTruthRuleGraphs
