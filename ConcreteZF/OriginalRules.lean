import ConcreteZF.ConstructibleOperationGraphs
import ConcreteZF.ConstructibleZF
import ConcreteZF.OperationalTraceFormula
import Mathlib.Tactic.DeriveFintype

/-!
# The exact original generation rules as finite first-order inference rules

The singleton-image rule retains its output-subset guard.  For the actual
Quine--Rosser coding every set is a set of pairs, so the pair-relation guard
is identically true. No unrestricted union or new singleton rule is added.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.OriginalRules

open FormulaCompiler DefinableClosure SetOperationDefinability
open Constructibility ClassGraphs FiniteTrace StageClosure

universe u

inductive Op
  | binaryUnion | intersection | difference | unionSet | product
  | domain | converse | compose | singletonLift
  deriving DecidableEq

instance : Fintype Op where
  elems := {.binaryUnion, .intersection, .difference, .unionSet, .product,
    .domain, .converse, .compose, .singletonLift}
  complete := by intro x; cases x <;> simp

abbrev arity : Op → Nat
  | .binaryUnion | .intersection | .difference | .product | .compose => 2
  | .unionSet | .domain | .converse | .singletonLift => 1

def rules (X : ZFSet.{u}) : RuleSystem ZFSet.{u} where
  Symbol := Op
  arity := arity
  rule
    | .binaryUnion, a, y => y = qrOps.binaryUnion (a 0) (a 1)
    | .intersection, a, y => y = qrOps.intersection (a 0) (a 1)
    | .difference, a, y => y = qrOps.difference (a 0) (a 1)
    | .unionSet, a, y => y = qrOps.unionSet (a 0)
    | .product, a, y => y = qrOps.product (a 0) (a 1)
    | .domain, a, y => y = qrOps.domain (a 0)
    | .converse, a, y => y = qrOps.converse (a 0)
    | .compose, a, y => y = qrOps.compose (a 0) (a 1)
    | .singletonLift, a, y => y = qrOps.singletonLift (a 0) ∧ y ⊆ X

def seed (X y : ZFSet.{u}) : Prop :=
  y = ∅ ∨ (∃ x, x ∈ X ∧ y = {x}) ∨ y = qrOps.diag X ∨
    y = qrOps.membershipRel X ∨ y = qrOps.intersectionRel X ∨
    y = qrOps.proj1 X ∨ y = qrOps.proj2 X

def singletonSeedFormula : Formula 2 :=
  .existsFirst (.conj (.member 0 2) (QR.unaryAt singletonGraph 1 0))

def seedFormula : Formula 2 :=
  QR.orFormula (QR.predAt emptyGraph 0) (QR.orFormula singletonSeedFormula
    (QR.orFormula diagGraph (QR.orFormula membershipGraph
      (QR.orFormula intersectionRelationGraph (QR.orFormula proj1Graph proj2Graph)))))

def ruleGraph : (s : Op) → Formula (arity s + 2)
  | .binaryUnion => rename Fin.castSucc binaryUnionGraph
  | .intersection => rename Fin.castSucc interGraph
  | .difference => rename Fin.castSucc diffGraph
  | .unionSet => rename Fin.castSucc unionGraph
  | .product => rename Fin.castSucc productGraph
  | .domain => rename Fin.castSucc domainGraph
  | .converse => rename Fin.castSucc converseGraph
  | .compose => rename Fin.castSucc composeGraph
  | .singletonLift => .conj (rename Fin.castSucc singletonLiftGraph)
      (QR.unaryAt ConstructibleReflection.subsetFormula 0 2)

theorem singletonSeedFormula_correct {X y : ZFSet.{u}}
    (hX : Constructible X) (hy : Constructible y) :
    singletonSeedFormula.holds QR.zmem Constructible
      (extend y (fun _ : Fin 1 => X)) ↔ ∃ x, x ∈ X ∧ y = {x} := by
  simp only [singletonSeedFormula, Formula.holds]
  constructor
  · rintro ⟨x, hxC, hxX, hsingle⟩
    exact ⟨x, hxX, (singletonAt_class 1 0 _ hy hxC).mp hsingle⟩
  · rintro ⟨x, hxX, heq⟩
    have hxC := constructible_transitive hX hxX
    exact ⟨x, hxC, hxX, (singletonAt_class 1 0 _ hy hxC).mpr heq⟩

theorem seedFormula_correct {X y : ZFSet.{u}}
    (hX : Constructible X) (hy : Constructible y) :
    seedFormula.holds QR.zmem Constructible
      (extend y (fun _ : Fin 1 => X)) ↔ seed X y := by
  simp only [seedFormula, LocalFormula.or_holds, LocalFormula.predAt_holds,
    extend_zero, emptyGraph_class hy, singletonSeedFormula_correct hX hy,
    diagGraph_class hX hy, membershipGraph_class hX hy,
    intersectionRelationGraph_class hX hy, proj1Graph_class hX hy,
    proj2Graph_class hX hy]
  rfl

private theorem graphAssignment_castSucc {n : Nat}
    (a : Assignment ZFSet.{u} n) (y X : ZFSet.{u}) :
    (fun i : Fin (n + 1) => graphAssignment a y X i.castSucc) = extend y a := by
  funext i
  simp only [graphAssignment, Fin.lastCases_castSucc]

private theorem normalize_one (a : Assignment ZFSet.{u} 1) :
    (fun _ : Fin 1 => a 0) = a := by
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

private theorem normalize_two (a : Assignment ZFSet.{u} 2) :
    extend (a 0) (fun _ : Fin 1 => a 1) = a := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rfl

theorem ruleGraph_correct (s : Op) (a : Assignment ZFSet.{u} (arity s))
    (y X : ZFSet.{u}) (ha : ∀ i, Constructible (a i))
    (hy : Constructible y) (_hX : Constructible X) :
    (ruleGraph s).holds QR.zmem Constructible (graphAssignment a y X) ↔
      (rules X).rule s a y := by
  cases s with
  | binaryUnion =>
    simp only [ruleGraph, rename_holds, graphAssignment_castSucc]
    simpa only [normalize_two a] using! binaryUnionGraph_class (ha 0) (ha 1) hy
  | intersection =>
    simp only [ruleGraph, rename_holds, graphAssignment_castSucc]
    simpa only [normalize_two a] using! interGraph_class (ha 0) (ha 1) hy
  | difference =>
    simp only [ruleGraph, rename_holds, graphAssignment_castSucc]
    simpa only [normalize_two a] using! diffGraph_class (ha 0) (ha 1) hy
  | unionSet =>
    simp only [ruleGraph, rename_holds, graphAssignment_castSucc]
    simpa only [normalize_one a] using! unionGraph_class (ha 0) hy
  | product =>
    simp only [ruleGraph, rename_holds, graphAssignment_castSucc]
    simpa only [normalize_two a] using! productGraph_class (ha 0) (ha 1) hy
  | domain =>
    simp only [ruleGraph, rename_holds, graphAssignment_castSucc]
    simpa only [normalize_one a] using! domainGraph_class (ha 0) hy
  | converse =>
    simp only [ruleGraph, rename_holds, graphAssignment_castSucc]
    simpa only [normalize_one a] using! converseGraph_class (ha 0) hy
  | compose =>
    simp only [ruleGraph, rename_holds, graphAssignment_castSucc]
    simpa only [normalize_two a] using! composeGraph_class (ha 0) (ha 1) hy
  | singletonLift =>
    change ((rename Fin.castSucc singletonLiftGraph).holds QR.zmem Constructible
        (graphAssignment a y X) ∧
      (QR.unaryAt ConstructibleReflection.subsetFormula 0 2).holds QR.zmem Constructible
        (graphAssignment a y X)) ↔
      y = qrOps.singletonLift (a 0) ∧ y ⊆ X
    rw [rename_holds, graphAssignment_castSucc, LocalFormula.unaryAt_holds]
    apply and_congr
    · simpa only [normalize_one a] using singletonLiftGraph_class (ha 0) hy
    · have hzero : graphAssignment a y X (0 : Fin 3) = y := by
        change graphAssignment a y X (0 : Fin 2).castSucc = y
        simp only [graphAssignment, Fin.lastCases_castSucc, extend_zero]
      have hlast : graphAssignment a y X (2 : Fin 3) = X := by
        change graphAssignment a y X (Fin.last 2) = X
        simp only [graphAssignment, Fin.lastCases_last]
      rw [hzero, hlast]
      exact ConstructibleReflection.subsetFormula_correct hy

theorem seed_constructible {X y : ZFSet.{u}} (hX : Constructible X)
    (hy : seed X y) : Constructible y := by
  rcases hy with rfl | ⟨x, hx, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · exact empty_constructible
  · exact constructible_singleton (constructible_transitive hX hx)
  · exact constructible_diag hX
  · exact constructible_membershipRel hX
  · exact constructible_intersectionRel hX
  · exact constructible_proj1 hX
  · exact constructible_proj2 hX

theorem rule_constructible {X : ZFSet.{u}} (s : Op)
    (a : Assignment ZFSet.{u} (arity s)) (y : ZFSet.{u})
    (ha : ∀ i, Constructible (a i)) (hr : (rules X).rule s a y) : Constructible y := by
  cases s with
  | binaryUnion => exact hr ▸ constructible_union (ha 0) (ha 1)
  | intersection => exact hr ▸ constructible_inter (ha 0) (ha 1)
  | difference => exact hr ▸ constructible_diff (ha 0) (ha 1)
  | unionSet => exact hr ▸ constructible_sUnion (ha 0)
  | product => exact hr ▸ constructible_product (ha 0) (ha 1)
  | domain => exact hr ▸ constructible_domain (ha 0)
  | converse => exact hr ▸ constructible_converse (ha 0)
  | compose => exact hr ▸ constructible_compose (ha 0) (ha 1)
  | singletonLift => exact hr.1 ▸ constructible_singletonLift (ha 0)

end OperationalUniverses.ConcreteZF.OriginalRules
