import ConcreteZF.ConstructibleHull
import ConcreteZF.RecursionInClass
import ConcreteZF.UnionRecurrences
import ConcreteZF.CodedDef

/-!
# Comparison with the independently defined constructible universe

Both inclusions use actual finite first-order graphs and the proved internal
recursion theorem. The upper inclusion uses the exact original relational
hull. The lower inclusion uses a finite truth-evaluation trace defining the
independent semantic Def operation. No comparison or model premises remain.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF

open FormulaCompiler Constructibility

universe u

 def relationalRecursionInL : ClassRecursion Constructible.{u} where
  model := constructible_is_ZFClass
  ordinal_mem := ordinalSet_constructible
  pair_mem := fun _ _ ha hb => constructible_qrPair ha hb
  pairGraph_correct := fun _ _ _ ha hb hy => pairGraph_constructible ha hb hy
  step := relationalHull qrOps
  stepGraph := OriginalRules.hullGraph
  step_mem := fun _ hX => OriginalRules.relationalHull_constructible hX
  stepGraph_correct := fun _ _ hX hY => OriginalRules.hullGraph_constructible hX hY
  stage := R qrOps
  stage_recursion := R_unionRecurrence qrOps rfl

/-- Every actual original relational stage is a member of independently
defined L. No hull, graph, model, or stage-construction hypothesis remains. -/
 theorem R_stage_constructible (α : Ordinal.{u}) : Constructible (R qrOps α) :=
  relationalRecursionInL.stage_mem α

 theorem relationalUniverse_subset_constructible {x : ZFSet.{u}}
    (hx : RelationalUniverse x) : Constructible x := by
  obtain ⟨α, hxα⟩ := hx
  exact constructible_transitive (R_stage_constructible α) hxα

 def constructibleRecursionInR : ClassRecursion RelationalUniverse.{u} where
  model := relationalUniverse_is_ZFClass
  ordinal_mem := RelationalReflection.ordinalSet_mem_relationalUniverse
  pair_mem := fun _ _ ha hb => StageClosure.global_point_pair qrHierarchy
    (hierarchy_directed qrOps rfl) ha hb
  pairGraph_correct := fun _ _ _ ha hb hy => QR.ClassLocal.pairGraph_relational ha hb hy
  step := Def
  stepGraph := CodedDef.defGraph
  step_mem := CodedDef.def_relational
  stepGraph_correct := fun X Y hX hY => CodedDef.defGraph_relational Y X hY hX
  stage := L
  stage_recursion := L_unionRecurrence

/-- Every actual stage of the independently defined semantic L hierarchy is
a member of the original relational universe. -/
 theorem L_stage_relational (α : Ordinal.{u}) : RelationalUniverse (L α) :=
  constructibleRecursionInR.stage_mem α

 theorem constructible_subset_relationalUniverse {x : ZFSet.{u}}
    (hx : Constructible x) : RelationalUniverse x := by
  obtain ⟨α, hxα⟩ := hx
  exact relationalUniverse_transitive (L_stage_relational α) hxα

/-- The original relational-power hierarchy has exactly the same class
union as the independently defined semantic constructible hierarchy. -/
 theorem relationalUniverse_eq_constructible :
    RelationalUniverse.{u} = Constructible := by
  funext x
  exact propext ⟨relationalUniverse_subset_constructible,
    constructible_subset_relationalUniverse⟩

/-- Membership form of the exact equality requested in the question. -/
 theorem exists_R_iff_constructible (x : ZFSet.{u}) :
    (∃ α : Ordinal.{u}, x ∈ R qrOps α) ↔ Constructible x := by
  change RelationalUniverse x ↔ Constructible x
  rw [relationalUniverse_eq_constructible]

end OperationalUniverses.ConcreteZF
