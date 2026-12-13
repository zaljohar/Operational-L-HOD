import ConcreteZF.CodedParameterSections
import ConcreteZF.CodedTruthDerivation
import ConcreteZF.DefinableSubsets

/-!
# From certified finite truth evaluation to the actual Def operation

The sole modular input is a finite formula recognizing the explicitly
constructed truth-derivation predicate.  The next module supplies that
formula using the proved natural-indexed trace compiler.  This module builds
the parameter-section certificate, proves its exact equivalence to the
independently defined Def(A), and derives the whole set Def(A) as a member of
the relational universe by its already proved Separation scheme.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.CodedDefCore

open FormulaCompiler DefinableClosure SetOperationDefinability StageClosure QR
open RelationalReflection FiniteTrace FiniteAssignments CodedTruthSets CodedExistential
open CodedParameterSections CodedTruthDerivation

universe u

/-- Free coordinates [candidate subset, local domain]. The five witnesses
are parameter arity, truth set, parameter graph, successor arity, and the
encoded certified truth state. -/
def memberFormula (generated : Formula 2) : Formula 2 :=
  .existsFirst (.existsFirst (.existsFirst (.existsFirst (.existsFirst
    (.conj (predAt finiteFormula 4)
      (.conj (unaryAt successorGraph 1 4)
        (.conj (pairAt pairGraph 0 1 3)
          (.conj (unaryAt generated 0 6)
            (.conj (assignmentAt 2 4 6) (sectionAt 5 6 4 3 2))))))))))

theorem memberFormula_correct (generated : Formula 2)
    (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (hgenerated : ∀ z, RelationalUniverse z →
      (generated.holds QR.zmem RelationalUniverse (extend z (fun _ : Fin 1 => A)) ↔
        Derivable (rules A) (Seed A) z))
    (Y : ZFSet.{u}) (hY : RelationalUniverse Y) :
    (memberFormula generated).holds QR.zmem RelationalUniverse
      (extend Y (fun _ : Fin 1 => A)) ↔ Y ∈ Constructibility.Def A := by
  simp only [memberFormula, Formula.holds, LocalFormula.predAt_holds,
    LocalFormula.unaryAt_holds, assignmentAt_holds, sectionAt_holds]
  constructor
  · rintro ⟨k, hkC, P, hPC, s, hsC, m, hmC, z, hzC,
      hk, hm, hz, hgen, hs, hsection⟩
    have hkf := (QR.ClassLocal.finiteFormula_local
      (fun _ hy _ hw => relationalUniverse_transitive hy hw)
      omega_mem_relationalUniverse (fun _ => k)).mp hk
    obtain ⟨n, rfl⟩ := hkf
    have hm' := (QR.ClassLocal.successorGraph_local
      (fun _ hy _ hw => relationalUniverse_transitive hy hw) hkC hmC).mp hm
    change m = natSet (n + 1) at hm'
    subst m
    have hz' := (pairAt_relational _ _ _ _ hzC hmC hPC).mp hz
    change z = encode (n + 1) P at hz'
    subst z
    have hd := (hgenerated _ hzC).mp hgen
    obtain ⟨p, rfl⟩ := (derivable_encode_iff A P (n + 1)).mp hd
    have hs' := (assignmentFormula_relational s (natSet n) A hsC hkC hA).mp hs
    obtain ⟨params, hparams, rfl⟩ := (isAssignment_iff_graph A s).mp hs'
    have hY' := (sectionGraph_relational Y A hY hA p params hparams).mp hsection
    rw [hY']
    exact Constructibility.separation_mem_Def A params p hparams
  · intro hDef
    obtain ⟨n, params, p, hparams, hYdef⟩ :=
      (Constructibility.mem_Def_iff_formula A Y).mp hDef
    have hn : RelationalUniverse (natSet.{u} n) := finite_in_relationalUniverse _ ⟨n, rfl⟩
    have hm : RelationalUniverse (natSet.{u} (n + 1)) :=
      finite_in_relationalUniverse _ ⟨n + 1, rfl⟩
    have hP : RelationalUniverse (truthSet A p) := truthSet_relational A hA p
    have hs : RelationalUniverse (assignmentGraph params) :=
      assignmentGraph_relational params (fun i => relationalUniverse_transitive hA (hparams i))
    have hz : RelationalUniverse (encode (n + 1) (truthSet A p)) :=
      global_point_pair qrHierarchy (hierarchy_directed qrOps rfl) hm hP
    refine ⟨natSet n, hn, truthSet A p, hP, assignmentGraph params, hs,
      natSet (n + 1), hm, encode (n + 1) (truthSet A p), hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (QR.ClassLocal.finiteFormula_local
        (fun _ hy _ hw => relationalUniverse_transitive hy hw)
        omega_mem_relationalUniverse (fun _ => natSet n)).mpr ⟨n, rfl⟩
    · exact (QR.ClassLocal.successorGraph_local
        (fun _ hy _ hw => relationalUniverse_transitive hy hw) hn hm).mpr rfl
    · exact (pairAt_relational _ _ _ _ hz hm hP).mpr rfl
    · exact (hgenerated _ hz).mpr
        ((derivable_encode_iff A (truthSet A p) (n + 1)).mpr ⟨p, rfl⟩)
    · exact (assignmentFormula_relational _ _ A hs hn hA).mpr
        (assignmentGraph_isAssignment A params hparams)
    · apply (sectionGraph_relational Y A hY hA p params hparams).mpr
      apply ZFSet.ext
      intro x
      rw [ZFSet.mem_sep]
      exact hYdef x

theorem def_relational (generated : Formula 2)
    (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (hgenerated : ∀ z, RelationalUniverse z →
      (generated.holds QR.zmem RelationalUniverse (extend z (fun _ : Fin 1 => A)) ↔
        Derivable (rules A) (Seed A) z)) :
    RelationalUniverse (Constructibility.Def A) := by
  obtain ⟨B, hB, hbound⟩ := relationalUniverse_almostUniversal (Constructibility.Def A)
    (fun _ h => mem_Def_relationalUniverse hA h)
  have hsep := separation (memberFormula generated) (fun _ : Fin 1 => A)
    (fun _ => hA) B hB
  have heq : ZFSet.sep
      (fun Y => (memberFormula generated).holds QR.zmem RelationalUniverse
        (extend Y (fun _ : Fin 1 => A))) B = Constructibility.Def A := by
    apply ZFSet.ext
    intro Y
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hYB, hform⟩
      exact (memberFormula_correct generated A hA hgenerated Y
        (relationalUniverse_transitive hB hYB)).mp hform
    · intro hDef
      exact ⟨hbound Y hDef, (memberFormula_correct generated A hA hgenerated Y
        (mem_Def_relationalUniverse hA hDef)).mpr hDef⟩
  exact heq ▸ hsep

def graphFormula (generated : Formula 2) : Formula 2 :=
  comprehensionGraph (memberFormula generated)

theorem graphFormula_correct (generated : Formula 2)
    (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (hgenerated : ∀ z, RelationalUniverse z →
      (generated.holds QR.zmem RelationalUniverse (extend z (fun _ : Fin 1 => A)) ↔
        Derivable (rules A) (Seed A) z))
    (D : ZFSet.{u}) (hD : RelationalUniverse D) :
    (graphFormula generated).holds QR.zmem RelationalUniverse
      (extend D (fun _ : Fin 1 => A)) ↔ D = Constructibility.Def A := by
  rw [graphFormula, LocalFormula.comprehension_holds]
  constructor
  · intro h
    apply ZFSet.ext
    intro Y
    constructor
    · intro hYD
      have hYC := relationalUniverse_transitive hD hYD
      exact (memberFormula_correct generated A hA hgenerated Y hYC).mp ((h Y hYC).mp hYD)
    · intro hDef
      have hYC := mem_Def_relationalUniverse hA hDef
      exact (h Y hYC).mpr ((memberFormula_correct generated A hA hgenerated Y hYC).mpr hDef)
  · rintro rfl Y hYC
    exact (memberFormula_correct generated A hA hgenerated Y hYC).symm

end OperationalUniverses.ConcreteZF.CodedDefCore
