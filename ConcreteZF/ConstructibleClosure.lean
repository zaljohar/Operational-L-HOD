import ConcreteZF.ConstructibleRelations
import ConcreteZF.ConstructibleSeeds

/-!
# Every individual original relational operation stays in L

This packages the independently proved closure theorems for exactly the
original finite generation rules. It asserts constructibility of each
finitely generated output; constructibility of the set collecting all such
outputs is a distinct obligation.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.Constructibility

open StageClosure

universe u

theorem constructible_generatedClosed {X : ZFSet.{u}} (hX : Constructible X) :
    GeneratedClosed qrOps X Constructible where
  empty_mem := empty_constructible
  singleton_mem := fun hx => constructible_singleton (constructible_transitive hX hx)
  diag_mem := constructible_diag hX
  membershipRel_mem := constructible_membershipRel hX
  intersectionRel_mem := constructible_intersectionRel hX
  proj1_mem := constructible_proj1 hX
  proj2_mem := constructible_proj2 hX
  binaryUnion_mem := constructible_union
  intersection_mem := constructible_inter
  difference_mem := constructible_diff
  unionSet_mem := constructible_sUnion
  product_mem := constructible_product
  domain_mem := constructible_domain
  converse_mem := constructible_converse
  compose_mem := constructible_compose
  singletonLift_mem := fun ha _ _ => constructible_singletonLift ha

theorem relGenerated_constructible {X y : ZFSet.{u}}
    (hX : Constructible X) (hy : RelGenerated qrOps X y) : Constructible y :=
  relGenerated_le (constructible_generatedClosed hX) hy

theorem relationalHull_members_constructible {X : ZFSet.{u}}
    (hX : Constructible X) {y : ZFSet.{u}}
    (hy : y ∈ relationalHull qrOps X) : Constructible y :=
  relGenerated_constructible hX ((mem_relationalHull qrOps rfl X y).mp hy)

end OperationalUniverses.ConcreteZF.Constructibility
