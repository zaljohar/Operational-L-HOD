import OperationalUniverses.Closure
import OperationalUniverses.FormulaCompiler
import OperationalUniverses.RankHierarchy

/-!
# Semantic ordinal definitions and an explicit operational comparison

`SemanticOD` uses genuine finite first-order formulas, evaluated in the full
ambient domain, and a finite tuple of designated ordinal parameters.  It is
defined independently of operational generation.

The comparison theorems isolate, by name, the mathematical inputs still needed
for an actual set universe: soundness of seeds and primitive operations,
reflection into the supplied local domains, realization of compiled singleton
relations by the actual operational signature, and the unary-union operation.
The central equality is proved from these inputs; it is not one of the inputs.

This module does not prove those reflection and realization hypotheses for
`ZFSet`, for actual rank sets, or for Quine--Rosser coding.  Its index types and
its predicate `isOrdinal` remain explicit parameters.
-/

namespace OperationalUniverses.OrdinalDefinability

open FormulaCompiler

universe u v w z

/-- Ordinal definability by a unique ambient first-order definition.
All quantifiers of the formula range over the entire supplied universe. -/
def SemanticOD {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) (x : U) : Prop :=
  ∃ (n : Nat) (params : Assignment U n) (p : Formula (n + 1)),
    (∀ i, isOrdinal (params i)) ∧
      ∀ y, p.holds mem (fun _ => True) (extend y params) ↔ y = x

/-- Hereditary semantic ordinal definability, using finite membership descent. -/
def SemanticHOD {U : Type u} (mem : U → U → Prop)
    (isOrdinal : U → Prop) : ClassOf U :=
  Hereditary.Her mem (SemanticOD mem isOrdinal)

/-- Local formula naming includes the domain conditions for the object and
all parameters.  This is independent of operational generation. -/
abbrev LocalOrdinalName {U : Type u} (mem : U → U → Prop)
    (D isOrdinal : U → Prop) (x : U) : Prop :=
  OrdinalFormulaName mem D isOrdinal x

theorem semanticOD_iff_fullDomainName {U : Type u}
    (mem : U → U → Prop) (isOrdinal : U → Prop) (x : U) :
    SemanticOD mem isOrdinal x ↔
      LocalOrdinalName mem (fun _ => True) isOrdinal x := by
  constructor
  · rintro ⟨n, params, p, ho, h⟩
    exact ⟨n, params, p, ho, (fun _ => True.intro), True.intro,
      (h x).mpr rfl, fun y _ hy => (h y).mp hy⟩
  · rintro ⟨n, params, p, ho, _, _, hx, hu⟩
    refine ⟨n, params, p, ho, ?_⟩
    intro y
    constructor
    · exact hu y True.intro
    · intro hyx
      subst y
      exact hx

/-- One local operational stage is actual finite generation from its seeds. -/
def OperationalFamily {U : Type u} {I : Type v}
    (sig : Signature.{u,w} U) (seed : I → ClassOf U) : I → ClassOf U :=
  fun i => Generated sig (seed i)

/-- Union of the local operational stages. -/
def OperationalOD {U : Type u} {I : Type v}
    (sig : Signature.{u,w} U) (seed : I → ClassOf U) : ClassOf U :=
  fun x => ∃ i, OperationalFamily sig seed i x

def OperationalHOD {U : Type u} {I : Type v}
    (mem : U → U → Prop) (sig : Signature.{u,w} U)
    (seed : I → ClassOf U) : ClassOf U :=
  Hereditary.Her mem (OperationalOD sig seed)

/-- The precise reflection input: an ambient ordinal definition can be
replaced by a local ordinal definition in one of the supplied domains.
This definition does not mention operational generation. -/
def ReflectsOrdinalDefinitions {U : Type u} {I : Type v}
    (mem : U → U → Prop) (isOrdinal : U → Prop)
    (domains : I → ClassOf U) : Prop :=
  ∀ x, SemanticOD mem isOrdinal x →
    ∃ i, LocalOrdinalName mem (domains i) isOrdinal x

/-- The explicit representation/lowering input.  If the already verified
finite-arity compiler gives a singleton section, the actual signature must
generate the corresponding singleton object.  This is the part that must be
instantiated with binary set-coded relational operations; it is not supplied
by the compiler theorem alone. -/
def RealizesCompiledSingletons {U : Type u} {I : Type v}
    (mem : U → U → Prop) (isOrdinal : U → Prop)
    (domains : I → ClassOf U) (sig : Signature.{u,w} U)
    (seed : I → ClassOf U) (singleton : U → U) : Prop :=
  ∀ (i : I) (n : Nat) (params : Assignment U n)
      (p : Formula (n + 1)) (x : U),
    (∀ j, isOrdinal (params j)) → TupleIn (domains i) params →
    parameterSection mem (domains i) (compile p) params = (fun y => y = x) →
    Generated sig (seed i) (singleton x)

/-- A primitive operation or an explicitly implemented term of the signature
must supply unary set union within each local generated family. -/
def GeneratedUnionClosed {U : Type u} {I : Type v}
    (sig : Signature.{u,w} U) (seed : I → ClassOf U)
    (setUnion : U → U) : Prop :=
  ∀ i x, Generated sig (seed i) x → Generated sig (seed i) (setUnion x)

section Soundness

variable {U : Type u} {I : Type v}
variable (mem : U → U → Prop) (isOrdinal : U → Prop)
variable (sig : Signature.{u,w} U) (seed : I → ClassOf U)

/-- Soundness is a finite-generation induction, not an assumed comparison. -/
theorem generated_semantic_sound
    (seedSound : ∀ i x, seed i x → SemanticOD mem isOrdinal x)
    (operationSound : Closed sig (SemanticOD mem isOrdinal)) :
    ∀ i x, OperationalFamily sig seed i x → SemanticOD mem isOrdinal x := by
  intro i
  exact generated_le (seedSound i) operationSound

theorem operational_semantic_sound
    (seedSound : ∀ i x, seed i x → SemanticOD mem isOrdinal x)
    (operationSound : Closed sig (SemanticOD mem isOrdinal)) :
    ∀ x, OperationalOD sig seed x → SemanticOD mem isOrdinal x := by
  rintro x ⟨i, hx⟩
  exact generated_semantic_sound mem isOrdinal sig seed
    seedSound operationSound i x hx

end Soundness

section Completeness

variable {U : Type u} {I : Type v}
variable (mem : U → U → Prop) (isOrdinal : U → Prop)
variable (domains : I → ClassOf U)
variable (sig : Signature.{u,w} U) (seed : I → ClassOf U)
variable (singleton setUnion : U → U)

/-- The finite-arity compiler discharges the logical part of local naming.
Only its realization as an actual generated singleton remains an input. -/
theorem generated_singleton_of_local_name
    (realize : RealizesCompiledSingletons mem isOrdinal domains sig seed singleton)
    (i : I) (x : U)
    (hx : LocalOrdinalName mem (domains i) isOrdinal x) :
    Generated sig (seed i) (singleton x) := by
  obtain ⟨n, params, p, ho, hp, hxd, hdef, hu⟩ := hx
  apply realize i n params p x ho hp
  exact compiled_unique_definition mem (domains i) p params hp x hxd hdef hu

/-- Completeness factors through reflection, the proved compiler, actual
singleton realization, and unary union.  No OD equality is a hypothesis. -/
theorem operational_semantic_complete
    (reflect : ReflectsOrdinalDefinitions mem isOrdinal domains)
    (realize : RealizesCompiledSingletons mem isOrdinal domains sig seed singleton)
    (unionClosed : GeneratedUnionClosed sig seed setUnion)
    (unionSingleton : ∀ x, setUnion (singleton x) = x) :
    ∀ x, SemanticOD mem isOrdinal x → OperationalOD sig seed x := by
  intro x hx
  obtain ⟨i, hlocal⟩ := reflect x hx
  have hs := generated_singleton_of_local_name mem isOrdinal domains sig seed
    singleton realize i x hlocal
  refine ⟨i, ?_⟩
  have hu := unionClosed i (singleton x) hs
  simpa only [unionSingleton x] using! hu

end Completeness

section Comparison

variable {U : Type u} {I : Type v}
variable (mem : U → U → Prop) (isOrdinal : U → Prop)
variable (domains : I → ClassOf U)
variable (sig : Signature.{u,w} U) (seed : I → ClassOf U)
variable (singleton setUnion : U → U)
variable (seedSound : ∀ i x, seed i x → SemanticOD mem isOrdinal x)
variable (operationSound : Closed sig (SemanticOD mem isOrdinal))
variable (reflect : ReflectsOrdinalDefinitions mem isOrdinal domains)
variable (realize : RealizesCompiledSingletons mem isOrdinal domains sig seed singleton)
variable (unionClosed : GeneratedUnionClosed sig seed setUnion)
variable (unionSingleton : ∀ x, setUnion (singleton x) = x)

include seedSound operationSound reflect realize unionClosed unionSingleton

/-- Conditional comparison with independently defined semantic OD.
Every uninstantiated mathematical input is visible in this theorem's type. -/
theorem operationalOD_eq_semanticOD :
    OperationalOD sig seed = SemanticOD mem isOrdinal := by
  funext x
  apply propext
  exact ⟨operational_semantic_sound mem isOrdinal sig seed seedSound operationSound x,
    operational_semantic_complete mem isOrdinal domains sig seed singleton setUnion
      reflect realize unionClosed unionSingleton x⟩

/-- The HOD comparison is derived from the proved conditional OD comparison. -/
theorem operationalHOD_eq_semanticHOD :
    OperationalHOD mem sig seed = SemanticHOD mem isOrdinal := by
  unfold OperationalHOD SemanticHOD
  exact congrArg (Hereditary.Her mem)
    (operationalOD_eq_semanticOD mem isOrdinal domains sig seed singleton setUnion
      seedSound operationSound reflect realize unionClosed unionSingleton)

/-- Exact stage identity for the well-founded accepted-rank recursion.
Instantiating the index with ordinals and proving ambient rank coverage are
separate obligations from the OD comparison. -/
theorem namedStages_iff_rank_and_semanticHOD {J : Type z}
    (lt : J → J → Prop) (wf : WellFounded lt) (a : J) (x : U) :
    RankHierarchy.namedStages mem lt wf (OperationalOD sig seed) a x ↔
      RankHierarchy.rankStages mem lt wf a x ∧ SemanticHOD mem isOrdinal x := by
  have hOD := operationalOD_eq_semanticOD mem isOrdinal domains sig seed
    singleton setUnion seedSound operationSound reflect realize unionClosed unionSingleton
  have h := RankHierarchy.namedStages_iff_rank_and_her mem lt wf
    (OperationalOD sig seed) a x
  rw [hOD] at h ⊢
  exact h

/-- With rank coverage supplied, the accepted-rank stages exhaust semantic
HOD.  Coverage and all reflection/representation inputs remain explicit. -/
theorem namedStages_exhaust_semanticHOD {J : Type z}
    (lt : J → J → Prop) (wf : WellFounded lt)
    (rankCoverage : ∀ x, ∃ a, RankHierarchy.rankStages mem lt wf a x) :
    Hereditary.StageUnion
        (RankHierarchy.namedStages mem lt wf (OperationalOD sig seed)) =
      SemanticHOD mem isOrdinal := by
  have hOD := operationalOD_eq_semanticOD mem isOrdinal domains sig seed
    singleton setUnion seedSound operationSound reflect realize unionClosed unionSingleton
  have h := RankHierarchy.namedStages_exhaust_her mem lt wf
    (OperationalOD sig seed) rankCoverage
  rw [hOD] at h ⊢
  exact h

end Comparison

end OperationalUniverses.OrdinalDefinability
