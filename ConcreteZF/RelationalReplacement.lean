import ConcreteZF.RelationalReflection
import OperationalUniverses.DefinableClosure

/-!
# Replacement and relative power sets in the relational universe

The Separation theorem and proved almost-universality of the actual class
give its internal power sets and every first-order functional Replacement
instance.  All quantifiers in the defining formulas range over the relational
universe; neither scheme is assumed as a premise.
-/

noncomputable section
namespace OperationalUniverses.ConcreteZF.RelationalReflection

open FormulaCompiler DefinableClosure

universe u

def subsetFormula : Formula 2 :=
  .neg (.existsFirst (.conj (.member 0 1) (.neg (.member 0 2))))

theorem subsetFormula_correct {x A : ZFSet.{u}} (hx : RelationalUniverse x) :
    subsetFormula.holds zmem RelationalUniverse
      (extend x (fun _ : Fin 1 => A)) ↔ x ⊆ A := by
  change (¬ ∃ z, RelationalUniverse z ∧ z ∈ x ∧ ¬ z ∈ A) ↔ x ⊆ A
  constructor
  · intro h z hz
    by_contra hzA
    exact h ⟨z, relationalUniverse_transitive hx hz, hz, hzA⟩
  · intro h ⟨z, _, hz, hn⟩
    exact hn (h hz)

/-- The power set internal to the relational universe is an actual member
of that universe.  It contains exactly its own subsets of the input set. -/
theorem relative_powerset (A : ZFSet.{u}) (hA : RelationalUniverse A) :
    RelationalUniverse (ZFSet.sep RelationalUniverse (ZFSet.powerset A)) := by
  let T := ZFSet.sep RelationalUniverse (ZFSet.powerset A)
  obtain ⟨B, hB, hTB⟩ := relationalUniverse_almostUniversal T
    (fun x hx => (ZFSet.mem_sep.mp hx).2)
  have hS := separation subsetFormula (fun _ : Fin 1 => A) (fun _ => hA) B hB
  have heq : ZFSet.sep
      (fun x => subsetFormula.holds zmem RelationalUniverse
        (extend x (fun _ : Fin 1 => A))) B = T := by
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_sep, ZFSet.mem_powerset, T]
    constructor
    · rintro ⟨hxB, hp⟩
      have hxC := relationalUniverse_transitive hB hxB
      exact ⟨(subsetFormula_correct hxC).mp hp, hxC⟩
    · rintro ⟨hxA, hxC⟩
      have hxT : x ∈ T := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr hxA, hxC⟩
      exact ⟨hTB x hxT, (subsetFormula_correct hxC).mpr hxA⟩
  change RelationalUniverse T
  exact heq ▸ hS

/-- In the image formula, the new existential input is coordinate zero,
the proposed output is coordinate one, and the bounding input set is two. -/
def imageRename {n : Nat} : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ))

def imageFormula {n : Nat} (p : Formula (n + 2)) : Formula (n + 2) :=
  .existsFirst (.conj (.member 0 2) (rename imageRename p))

theorem imageFormula_correct {n : Nat} (p : Formula (n + 2))
    (params : Assignment ZFSet.{u} n) (A y : ZFSet.{u})
    (hA : RelationalUniverse A) :
    (imageFormula p).holds zmem RelationalUniverse
      (extend y (extend A params)) ↔
      ∃ x, x ∈ A ∧ p.holds zmem RelationalUniverse (extend y (extend x params)) := by
  simp only [imageFormula, Formula.holds, rename_holds]
  have hreorder (x : ZFSet.{u}) :
      (fun i => extend x (extend y (extend A params)) (imageRename i)) =
        extend y (extend x params) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  simp only [hreorder]
  constructor
  · rintro ⟨x, _, hxA, hp⟩
    exact ⟨x, hxA, hp⟩
  · rintro ⟨x, hxA, hp⟩
    exact ⟨x, relationalUniverse_transitive hA hxA, hxA, hp⟩

/-- Every first-order functional image of a member of the relational
universe is itself a member.  The formula uses arbitrary parameters in that
universe and is interpreted with quantifiers ranging over the universe. -/
theorem replacement {n : Nat} (p : Formula (n + 2))
    (params : Assignment ZFSet.{u} n) (hparams : TupleIn RelationalUniverse params)
    (A : ZFSet.{u}) (hA : RelationalUniverse A)
    (htotal : ∀ x, x ∈ A → ∃ y, RelationalUniverse y ∧
      p.holds zmem RelationalUniverse (extend y (extend x params)))
    (hunique : ∀ x, x ∈ A → ∀ y z, RelationalUniverse y → RelationalUniverse z →
      p.holds zmem RelationalUniverse (extend y (extend x params)) →
      p.holds zmem RelationalUniverse (extend z (extend x params)) → y = z) :
    ∃ B : ZFSet.{u}, RelationalUniverse B ∧ ∀ y,
      y ∈ B ↔ RelationalUniverse y ∧
        ∃ x, x ∈ A ∧ p.holds zmem RelationalUniverse (extend y (extend x params)) := by
  choose f hfC hfp using fun x : A => htotal x.1 x.2
  let T : ZFSet.{u} := ZFSet.range f
  have hTC : ∀ y, y ∈ T → RelationalUniverse y := by
    intro y hy
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hy
    exact hfC x
  obtain ⟨D, hD, hTD⟩ := relationalUniverse_almostUniversal T hTC
  let B := ZFSet.sep
    (fun y => (imageFormula p).holds zmem RelationalUniverse (extend y (extend A params))) D
  refine ⟨B, separation (imageFormula p) (extend A params)
    (tupleIn_extend_iff.mpr ⟨hA, hparams⟩) D hD, ?_⟩
  intro y
  change y ∈ ZFSet.sep _ D ↔ _
  rw [ZFSet.mem_sep, imageFormula_correct p params A y hA]
  constructor
  · rintro ⟨hyD, hx⟩
    exact ⟨relationalUniverse_transitive hD hyD, hx⟩
  · rintro ⟨hyC, x, hxA, hp⟩
    refine ⟨?_, x, hxA, hp⟩
    have heq : y = f ⟨x, hxA⟩ := hunique x hxA y (f ⟨x, hxA⟩)
      hyC (hfC ⟨x, hxA⟩) hp (hfp ⟨x, hxA⟩)
    apply hTD
    exact ZFSet.mem_range.mpr ⟨⟨x, hxA⟩, heq.symm⟩

end OperationalUniverses.ConcreteZF.RelationalReflection
