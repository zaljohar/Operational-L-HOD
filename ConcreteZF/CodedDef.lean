import ConcreteZF.CodedDefCore
import ConcreteZF.CodedTruthTraceFormula

/-!
# The actual first-order graph of Def and its relational closure

The finite generation formula is constructed and proved correct in the
imported trace development. Applying the parameter-section and Separation
arguments gives the independent Def operation as a whole set, not merely
its individual members. The theorems below have no satisfaction, reflection,
model, graph-definability, or collection hypothesis.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.CodedDef

open FormulaCompiler

universe u

def defMemberFormula : Formula 2 :=
  CodedDefCore.memberFormula CodedTruthTraceFormula.generatedFormula

def defGraph : Formula 2 :=
  CodedDefCore.graphFormula CodedTruthTraceFormula.generatedFormula

theorem defMemberFormula_relational (Y A : ZFSet.{u})
    (hY : RelationalUniverse Y) (hA : RelationalUniverse A) :
    defMemberFormula.holds QR.zmem RelationalUniverse
      (extend Y (fun _ : Fin 1 => A)) ↔ Y ∈ Constructibility.Def A :=
  CodedDefCore.memberFormula_correct CodedTruthTraceFormula.generatedFormula A hA
    (CodedTruthTraceFormula.generatedFormula_correct A hA) Y hY

/-- The whole independently defined definable power set is generated. -/
theorem def_relational (A : ZFSet.{u}) (hA : RelationalUniverse A) :
    RelationalUniverse (Constructibility.Def A) :=
  CodedDefCore.def_relational CodedTruthTraceFormula.generatedFormula A hA
    (CodedTruthTraceFormula.generatedFormula_correct A hA)

/-- One concrete finite formula defines the actual Def operation inside the
actual relational universe. -/
theorem defGraph_relational (D A : ZFSet.{u})
    (hD : RelationalUniverse D) (hA : RelationalUniverse A) :
    defGraph.holds QR.zmem RelationalUniverse
      (extend D (fun _ : Fin 1 => A)) ↔ D = Constructibility.Def A :=
  CodedDefCore.graphFormula_correct CodedTruthTraceFormula.generatedFormula A hA
    (CodedTruthTraceFormula.generatedFormula_correct A hA) D hD

end OperationalUniverses.ConcreteZF.CodedDef
