import ConcreteZF.OriginalRules

/-!
# The finite inference rules are exactly the original relational closure

This comparison retains the restricted singleton seed and the conditional
singleton-image rule. It does not enlarge the original closure operation.
-/

namespace OperationalUniverses.ConcreteZF.OriginalRules

open FormulaCompiler FiniteTrace StageClosure

universe u


 theorem derivable_relGenerated (X : ZFSet.{u}) :
    ∀ y, Derivable (rules X) (seed X) y → RelGenerated qrOps X y := by
  apply derivable_le
  · intro y hy
    rcases hy with rfl | ⟨x, hx, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · exact .empty
    · exact .singleton hx
    · exact .diag
    · exact .membershipRel
    · exact .intersectionRel
    · exact .proj1
    · exact .proj2
  · intro s a y ha hr
    cases s with
    | binaryUnion => exact hr ▸ RelGenerated.binaryUnion (ha (0 : Fin 2)) (ha (1 : Fin 2))
    | intersection => exact hr ▸ RelGenerated.intersection (ha (0 : Fin 2)) (ha (1 : Fin 2))
    | difference => exact hr ▸ RelGenerated.difference (ha (0 : Fin 2)) (ha (1 : Fin 2))
    | unionSet => exact hr ▸ RelGenerated.unionSet (ha (0 : Fin 1))
    | product => exact hr ▸ RelGenerated.product (ha (0 : Fin 2)) (ha (1 : Fin 2))
    | domain => exact hr ▸ RelGenerated.domain (ha (0 : Fin 1))
    | converse => exact hr ▸ RelGenerated.converse (ha (0 : Fin 1))
    | compose => exact hr ▸ RelGenerated.compose (ha (0 : Fin 2)) (ha (1 : Fin 2))
    | singletonLift =>
      rcases hr with ⟨rfl, hsub⟩
      exact RelGenerated.singletonLift (ha (0 : Fin 1)) trivial (fun _ hz => hsub hz)

 theorem derivable_closed (X : ZFSet.{u}) :
    GeneratedClosed qrOps X (Derivable (rules X) (seed X)) where
  empty_mem := .basic (Or.inl rfl)
  singleton_mem := by
    intro x hx
    exact .basic (Or.inr (Or.inl ⟨x, hx, rfl⟩))
  diag_mem := .basic (by simp [seed])
  membershipRel_mem := .basic (by simp [seed])
  intersectionRel_mem := .basic (by simp [seed])
  proj1_mem := .basic (by simp [seed])
  proj2_mem := .basic (by simp [seed])
  binaryUnion_mem := by
    intro a b ha hb
    exact Derivable.step (rules := rules X) (seed := seed X) Op.binaryUnion (extend a (fun _ : Fin 1 => b)) _ rfl
      (fun i => Fin.cases ha (fun _ => hb) i)
  intersection_mem := by
    intro a b ha hb
    exact Derivable.step (rules := rules X) (seed := seed X) Op.intersection (extend a (fun _ : Fin 1 => b)) _ rfl
      (fun i => Fin.cases ha (fun _ => hb) i)
  difference_mem := by
    intro a b ha hb
    exact Derivable.step (rules := rules X) (seed := seed X) Op.difference (extend a (fun _ : Fin 1 => b)) _ rfl
      (fun i => Fin.cases ha (fun _ => hb) i)
  unionSet_mem := by
    intro a ha
    exact Derivable.step (rules := rules X) (seed := seed X) Op.unionSet (fun _ : Fin 1 => a) _ rfl (fun _ => ha)
  product_mem := by
    intro a b ha hb
    exact Derivable.step (rules := rules X) (seed := seed X) Op.product (extend a (fun _ : Fin 1 => b)) _ rfl
      (fun i => Fin.cases ha (fun _ => hb) i)
  domain_mem := by
    intro a ha
    exact Derivable.step (rules := rules X) (seed := seed X) Op.domain (fun _ : Fin 1 => a) _ rfl (fun _ => ha)
  converse_mem := by
    intro a ha
    exact Derivable.step (rules := rules X) (seed := seed X) Op.converse (fun _ : Fin 1 => a) _ rfl (fun _ => ha)
  compose_mem := by
    intro a b ha hb
    exact Derivable.step (rules := rules X) (seed := seed X) Op.compose (extend a (fun _ : Fin 1 => b)) _ rfl
      (fun i => Fin.cases ha (fun _ => hb) i)
  singletonLift_mem := by
    intro a ha _ hsub
    exact Derivable.step (rules := rules X) (seed := seed X) Op.singletonLift (fun _ : Fin 1 => a) _
      ⟨rfl, fun {_} hz => hsub _ hz⟩ (fun _ => ha)

 theorem derivable_iff_relGenerated (X y : ZFSet.{u}) :
    Derivable (rules X) (seed X) y ↔ RelGenerated qrOps X y :=
  ⟨derivable_relGenerated X y, relGenerated_le (derivable_closed X)⟩

end OperationalUniverses.ConcreteZF.OriginalRules
