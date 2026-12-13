import ConcreteZF.RelationalOrdinals
import ConcreteZF.DefinableSubsets

/-!
# Explicit ZF axioms for the actual relational class

The interface below spells out all ordinary ZF axioms.  The two axiom schemes
quantify over the independently defined finite first-order syntax and use
semantics with quantifiers restricted to the class.  This is not an opaque
predicate called `isInnerModel`, and its fields are all proved for the actual
relational universe below.  Ordinal containment is proved as well.

The full comparison also needs a uniform internal definition of Def and its
ordinal recursion. These are proved in `CodedDef.lean`, `RecursionInClass.lean`,
and `LComparison.lean`; no assumption that definable classes are sets is used.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF

open FormulaCompiler StageClosure

universe u

/-- Explicit semantic ZF axioms for a transitive class of actual ZF sets.
The set operations in the elementary clauses are the external operations,
which have the same membership relations on a transitive class. -/
structure TransitiveZFClass (C : ZFSet.{u} → Prop) : Prop where
  transitive : Hereditary.TransitiveClass (fun x y => x ∈ y) C
  extensionality : ∀ a b, C a → C b →
    (∀ z, C z → (z ∈ a ↔ z ∈ b)) → a = b
  empty : C ∅
  pairing : ∀ a b, C a → C b → C ({a, b} : ZFSet)
  unionSet : ∀ a, C a → C (ZFSet.sUnion a)
  powerSet : ∀ a, C a → C (ZFSet.sep C (ZFSet.powerset a))
  infinity : ∃ I : ZFSet.{u}, C I ∧ (∅ : ZFSet) ∈ I ∧
    ∀ x, x ∈ I → insert x x ∈ I
  separation : ∀ {n : Nat} (p : Formula (n + 1))
    (params : Assignment ZFSet.{u} n), TupleIn C params → ∀ a, C a →
      C (ZFSet.sep (fun x => p.holds (fun a b => a ∈ b) C
        (extend x params)) a)
  replacement : ∀ {n : Nat} (p : Formula (n + 2))
    (params : Assignment ZFSet.{u} n), TupleIn C params → ∀ A, C A →
    (∀ x, x ∈ A → ∃ y, C y ∧
      p.holds (fun a b => a ∈ b) C (extend y (extend x params))) →
    (∀ x, x ∈ A → ∀ y z, C y → C z →
      p.holds (fun a b => a ∈ b) C (extend y (extend x params)) →
      p.holds (fun a b => a ∈ b) C (extend z (extend x params)) → y = z) →
    ∃ B, C B ∧ ∀ y, y ∈ B ↔ C y ∧
      ∃ x, x ∈ A ∧ p.holds (fun a b => a ∈ b) C (extend y (extend x params))
  foundation : ∀ a, C a → a ≠ ∅ →
    ∃ b, C b ∧ b ∈ a ∧ a ∩ b = ∅

/-- The original relational hierarchy gives a concrete transitive ZF class.
There are no operation-law, reflection, scheme, or model assumptions. -/
theorem relationalUniverse_is_ZFClass : TransitiveZFClass RelationalUniverse.{u} where
  transitive := relationalUniverse_transitive
  extensionality := by
    intro a b ha hb h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact (h z (relationalUniverse_transitive ha hz)).mp hz
    · intro hz
      exact (h z (relationalUniverse_transitive hb hz)).mpr hz
  empty := global_empty qrHierarchy ⟨0⟩
  pairing := by
    intro a b ha hb
    have h := global_binaryUnion qrHierarchy (hierarchy_directed qrOps rfl)
      (global_singleton qrHierarchy ha) (global_singleton qrHierarchy hb)
    have he : qrOps.binaryUnion (qrOps.singleton a) (qrOps.singleton b) =
        ({a, b} : ZFSet) := by
      apply ZFSet.ext
      intro z
      change z ∈ ({a} : ZFSet) ∪ {b} ↔ z ∈ ({a, b} : ZFSet)
      simp only [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_pair]
    exact he ▸ h
  unionSet := fun _ ha => global_unionSet qrHierarchy ha
  powerSet := RelationalReflection.relative_powerset
  infinity := ⟨ZFSet.omega, RelationalReflection.omega_mem_relationalUniverse,
    ZFSet.omega_zero, fun _ hx => ZFSet.omega_succ hx⟩
  separation := RelationalReflection.separation
  replacement := RelationalReflection.replacement
  foundation := by
    intro a ha hne
    obtain ⟨b, hb, hmin⟩ := ZFSet.regularity a hne
    exact ⟨b, relationalUniverse_transitive ha hb, hb, hmin⟩

/-- A transitive ZF class containing every actual ordinal, with both claims
proved for the actual original relational hierarchy. -/
theorem relationalUniverse_innerModel_properties :
    TransitiveZFClass RelationalUniverse.{u} ∧
      ∀ x : ZFSet.{u}, x.IsOrdinal → RelationalUniverse x :=
  ⟨relationalUniverse_is_ZFClass, fun _ hx =>
    RelationalReflection.ordinal_mem_relationalUniverse hx⟩

end OperationalUniverses.ConcreteZF
