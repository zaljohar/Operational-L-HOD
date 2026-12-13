import ConcreteZF.ConstructibleClosure
import ConcreteZF.RelationalZF
import ConcreteZF.QRClassLocal

/-!
# Reflection, Separation, Replacement and ZF for the independently defined L

Reflection is proved by bounding witnesses in actual L stages and iterating
these bounds through omega. Its Separation proof uses the actual Def
successor rule directly. Almost-universality then supplies relative power
sets and all first-order Replacement instances.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.ConstructibleReflection

open FormulaCompiler DefinableClosure Constructibility
open RelationalReflection
open _root_.ConcreteZF.ReflectionLogic

universe u

abbrev zmem (x y : ZFSet.{u}) : Prop := x ∈ y

def StagePred (α : Ordinal.{u}) (x : ZFSet.{u}) : Prop := x ∈ L α

theorem stagePred_mono {α β : Ordinal.{u}} (h : α ≤ β)
    {x : ZFSet.{u}} : StagePred α x → StagePred β x :=
  fun hx => L_monotone α β h hx

theorem stagePred_global {α : Ordinal.{u}} {x : ZFSet.{u}}
    (hx : StagePred α x) : Constructible x := ⟨α, hx⟩

abbrev StageAssignment (α : Ordinal.{u}) (n : Nat) :=
  Fin n → (L α)

abbrev WitnessIndex {n : Nat} (p : Formula (n + 1)) (α : Ordinal.{u}) :=
  {a : StageAssignment α n // ∃ x : ZFSet.{u}, Constructible x ∧
    p.holds zmem Constructible (extend x (fun i => (a i).1))}

def witnessStage {n : Nat} (p : Formula (n + 1)) (α : Ordinal.{u})
    (a : WitnessIndex p α) : Ordinal.{u} :=
  Classical.choose (Classical.choose_spec a.2).1

theorem witnessStage_spec {n : Nat} (p : Formula (n + 1)) (α : Ordinal.{u})
    (a : WitnessIndex p α) :
    StagePred (witnessStage p α a) (Classical.choose a.2) :=
  Classical.choose_spec (Classical.choose_spec a.2).1

def existentialBound {n : Nat} (p : Formula (n + 1)) (α : Ordinal.{u}) :
    Ordinal.{u} := ⨆ a : WitnessIndex p α, witnessStage p α a

theorem existentialBound_spec {n : Nat} (p : Formula (n + 1))
    (α : Ordinal.{u}) (a : Assignment ZFSet.{u} n)
    (ha : TupleIn (StagePred α) a)
    (hex : ∃ x, Constructible x ∧ p.holds zmem Constructible (extend x a)) :
    ∃ x, StagePred (existentialBound p α) x ∧
      p.holds zmem Constructible (extend x a) := by
  let b : WitnessIndex p α := ⟨fun i => ⟨a i, ha i⟩, hex⟩
  refine ⟨Classical.choose b.2, ?_, (Classical.choose_spec b.2).2⟩
  exact stagePred_mono (Ordinal.le_iSup (witnessStage p α) b)
    (witnessStage_spec p α b)

def closureBound : {n : Nat} → Formula n → Ordinal.{u} → Ordinal.{u}
  | _, .falsum, α => Order.succ α
  | _, .equal _ _, α => Order.succ α
  | _, .member _ _, α => Order.succ α
  | _, .conj p q, α => max (closureBound p α) (closureBound q α)
  | _, .neg p, α => closureBound p α
  | _, .existsFirst p, α => max (closureBound p α) (existentialBound p α)

theorem lt_closureBound {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    α < closureBound p α := by
  induction p with
  | falsum => exact Order.lt_succ α
  | equal i j => exact Order.lt_succ α
  | member i j => exact Order.lt_succ α
  | conj p q ihp ihq => exact ihp.trans_le (le_max_left _ _)
  | neg p ih => exact ih
  | existsFirst p ih => exact ih.trans_le (le_max_left _ _)

theorem closureBound_spec {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    RelativeBounds zmem Constructible (StagePred α)
      (StagePred (closureBound p α)) p := by
  induction p with
  | falsum => trivial
  | equal i j => trivial
  | member i j => trivial
  | conj p q ihp ihq =>
    exact ⟨relativeBounds_mono zmem (fun _ => stagePred_mono (le_max_left _ _)) p ihp,
      relativeBounds_mono zmem (fun _ => stagePred_mono (le_max_right _ _)) q ihq⟩
  | neg p ih => exact ih
  | existsFirst p ih =>
    refine ⟨?_, relativeBounds_mono zmem
      (fun _ => stagePred_mono (le_max_left _ _)) p ih⟩
    intro a ha hex
    obtain ⟨x, hx, hp⟩ := existentialBound_spec p α a ha hex
    exact ⟨x, stagePred_mono (le_max_right _ _) hx, hp⟩

def stageSequence {n : Nat} (p : Formula n) (α : Ordinal.{u}) : Nat → Ordinal.{u}
  | 0 => α
  | k + 1 => closureBound p (stageSequence p α k)

theorem stageSequence_strict {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    StrictMono (stageSequence p α) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact lt_closureBound p (stageSequence p α k)

def reflectingOrdinal {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    Ordinal.{u} := ⨆ k : Nat, stageSequence p α k

theorem stageSequence_lt {n : Nat} (p : Formula n) (α : Ordinal.{u}) (k : Nat) :
    stageSequence p α k < reflectingOrdinal p α :=
  ((stageSequence_strict p α) (Nat.lt_succ_self k)).trans_le
    (Ordinal.le_iSup (stageSequence p α) (k + 1))

theorem lt_reflectingOrdinal {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    α < reflectingOrdinal p α := stageSequence_lt p α 0

theorem reflectingOrdinal_isLimit {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    Order.IsSuccLimit (reflectingOrdinal p α) := by
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · exact ne_of_gt ((bot_le).trans_lt (lt_reflectingOrdinal p α))
  · intro β hβ
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hβ
    exact (Order.succ_le_iff.mpr hk).trans_lt (stageSequence_lt p α k)

theorem unionStagePred_eq {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    unionDomains (fun k => StagePred (stageSequence p α k)) =
      StagePred (reflectingOrdinal p α) := by
  funext x
  apply propext
  constructor
  · rintro ⟨k, hk⟩
    exact stagePred_mono (stageSequence_lt p α k).le hk
  · intro hx
    obtain ⟨β, hβ, hxβ⟩ := (mem_L_limit _ (reflectingOrdinal_isLimit p α) x).mp hx
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hβ
    exact ⟨k, stagePred_mono hk.le hxβ⟩

theorem reflects_at_reflectingOrdinal {n : Nat} (p : Formula n)
    (α : Ordinal.{u}) (a : Assignment ZFSet.{u} n)
    (ha : TupleIn (StagePred (reflectingOrdinal p α)) a) :
    p.holds zmem (StagePred (reflectingOrdinal p α)) a ↔
      p.holds zmem Constructible a := by
  apply reflects_of_relativeBounds zmem Constructible
    (StagePred (reflectingOrdinal p α)) (fun _ => stagePred_global) p ?_ a ha
  rw [← unionStagePred_eq p α]
  exact relativeBounds_union zmem Constructible
    (fun k => StagePred (stageSequence p α k))
    (fun h _ => stagePred_mono ((stageSequence_strict p α).monotone h)) p
    (fun k => closureBound_spec p (stageSequence p α k))

/-- Every finite formula about the independently defined constructible universe reflects to
arbitrarily high nonzero limit stages of its constructible hierarchy. -/
theorem exists_reflecting_limit {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    ∃ θ : Ordinal.{u}, α < θ ∧ Order.IsSuccLimit θ ∧
      ∀ a : Assignment ZFSet.{u} n, TupleIn (fun x => x ∈ L θ) a →
        (p.holds zmem (fun x => x ∈ L θ) a ↔
          p.holds zmem Constructible a) :=
  ⟨reflectingOrdinal p α, lt_reflectingOrdinal p α,
    reflectingOrdinal_isLimit p α, reflects_at_reflectingOrdinal p α⟩


/-! ## Separation from the actual Def successor rule -/

theorem separation {n : Nat} (p : Formula (n + 1))
    (params : Assignment ZFSet.{u} n) (hparams : TupleIn Constructible params)
    (A : ZFSet.{u}) (hA : Constructible A) :
    Constructible (ZFSet.sep
      (fun x => p.holds zmem Constructible (extend x params)) A) := by
  obtain ⟨α, hα⟩ := constructible_stageBounded A
    (fun _ hx => constructible_transitive hA hx)
  choose inds hinds using hparams
  let β : Ordinal.{u} := ⨆ i : Fin n, inds i
  obtain ⟨θ, hθ, _, hreflect⟩ := exists_reflecting_limit p (max α β)
  have hAθ : ∀ x, x ∈ A → x ∈ L θ := by
    intro x hx
    exact L_monotone α θ ((le_max_left _ _).trans hθ.le) (hα hx)
  have hparamsθ : TupleIn (fun x => x ∈ L θ) params := by
    intro i
    exact L_monotone (inds i) θ
      ((Ordinal.le_iSup inds i).trans ((le_max_right α β).trans hθ.le))
      (hinds i)
  let S := ZFSet.sep (fun x => p.holds zmem (fun x => x ∈ L θ) (extend x params)) (L θ)
  have hSC : Constructible S := by
    refine ⟨Order.succ θ, ?_⟩
    rw [L_succ]
    exact separation_mem_Def (L θ) params p hparamsθ
  have hi : Constructible (A ∩ S) := constructible_inter hA hSC
  have heq : A ∩ S = ZFSet.sep
      (fun x => p.holds zmem Constructible (extend x params)) A := by
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_inter, ZFSet.mem_sep, S]
    constructor
    · rintro ⟨hxA, hxθ, hp⟩
      exact ⟨hxA, (hreflect (extend x params)
        (tupleIn_extend_iff.mpr ⟨hxθ, hparamsθ⟩)).mp hp⟩
    · rintro ⟨hxA, hp⟩
      refine ⟨hxA, hAθ x hxA, ?_⟩
      exact (hreflect (extend x params)
        (tupleIn_extend_iff.mpr ⟨hAθ x hxA, hparamsθ⟩)).mpr hp
  exact heq ▸ hi

def subsetFormula : Formula 2 :=
  .neg (.existsFirst (.conj (.member 0 1) (.neg (.member 0 2))))

theorem subsetFormula_correct {x A : ZFSet.{u}} (hx : Constructible x) :
    subsetFormula.holds zmem Constructible
      (extend x (fun _ : Fin 1 => A)) ↔ x ⊆ A := by
  change (¬ ∃ z, Constructible z ∧ z ∈ x ∧ ¬ z ∈ A) ↔ x ⊆ A
  constructor
  · intro h z hz
    by_contra hzA
    exact h ⟨z, constructible_transitive hx hz, hz, hzA⟩
  · intro h ⟨z, _, hz, hn⟩
    exact hn (h hz)

/-- The power set internal to the constructible universe is an actual member
of that universe.  It contains exactly its own subsets of the input set. -/
theorem relative_powerset (A : ZFSet.{u}) (hA : Constructible A) :
    Constructible (ZFSet.sep Constructible (ZFSet.powerset A)) := by
  let T := ZFSet.sep Constructible (ZFSet.powerset A)
  obtain ⟨B, hB, hTB⟩ := constructible_almostUniversal T
    (fun x hx => (ZFSet.mem_sep.mp hx).2)
  have hS := separation subsetFormula (fun _ : Fin 1 => A) (fun _ => hA) B hB
  have heq : ZFSet.sep
      (fun x => subsetFormula.holds zmem Constructible
        (extend x (fun _ : Fin 1 => A))) B = T := by
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_sep, ZFSet.mem_powerset, T]
    constructor
    · rintro ⟨hxB, hp⟩
      have hxC := constructible_transitive hB hxB
      exact ⟨(subsetFormula_correct hxC).mp hp, hxC⟩
    · rintro ⟨hxA, hxC⟩
      have hxT : x ∈ T := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr hxA, hxC⟩
      exact ⟨hTB hxT, (subsetFormula_correct hxC).mpr hxA⟩
  change Constructible T
  exact heq ▸ hS

/-- In the image formula, the new existential input is coordinate zero,
the proposed output is coordinate one, and the bounding input set is two. -/
def imageRename {n : Nat} : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ))

def imageFormula {n : Nat} (p : Formula (n + 2)) : Formula (n + 2) :=
  .existsFirst (.conj (.member 0 2) (rename imageRename p))

theorem imageFormula_correct {n : Nat} (p : Formula (n + 2))
    (params : Assignment ZFSet.{u} n) (A y : ZFSet.{u})
    (hA : Constructible A) :
    (imageFormula p).holds zmem Constructible
      (extend y (extend A params)) ↔
      ∃ x, x ∈ A ∧ p.holds zmem Constructible (extend y (extend x params)) := by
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
    exact ⟨x, constructible_transitive hA hxA, hxA, hp⟩

/-- Every first-order functional image of a member of the relational
universe is itself a member.  The formula uses arbitrary parameters in that
universe and is interpreted with quantifiers ranging over the universe. -/
theorem replacement {n : Nat} (p : Formula (n + 2))
    (params : Assignment ZFSet.{u} n) (hparams : TupleIn Constructible params)
    (A : ZFSet.{u}) (hA : Constructible A)
    (htotal : ∀ x, x ∈ A → ∃ y, Constructible y ∧
      p.holds zmem Constructible (extend y (extend x params)))
    (hunique : ∀ x, x ∈ A → ∀ y z, Constructible y → Constructible z →
      p.holds zmem Constructible (extend y (extend x params)) →
      p.holds zmem Constructible (extend z (extend x params)) → y = z) :
    ∃ B : ZFSet.{u}, Constructible B ∧ ∀ y,
      y ∈ B ↔ Constructible y ∧
        ∃ x, x ∈ A ∧ p.holds zmem Constructible (extend y (extend x params)) := by
  choose f hfC hfp using fun x : A => htotal x.1 x.2
  let T : ZFSet.{u} := ZFSet.range f
  have hTC : ∀ y, y ∈ T → Constructible y := by
    intro y hy
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hy
    exact hfC x
  obtain ⟨D, hD, hTD⟩ := constructible_almostUniversal T hTC
  let B := ZFSet.sep
    (fun y => (imageFormula p).holds zmem Constructible (extend y (extend A params))) D
  refine ⟨B, separation (imageFormula p) (extend A params)
    (tupleIn_extend_iff.mpr ⟨hA, hparams⟩) D hD, ?_⟩
  intro y
  change y ∈ ZFSet.sep _ D ↔ _
  rw [ZFSet.mem_sep, imageFormula_correct p params A y hA]
  constructor
  · rintro ⟨hyD, hx⟩
    exact ⟨constructible_transitive hD hyD, hx⟩
  · rintro ⟨hyC, x, hxA, hp⟩
    refine ⟨?_, x, hxA, hp⟩
    have heq : y = f ⟨x, hxA⟩ := hunique x hxA y (f ⟨x, hxA⟩)
      hyC (hfC ⟨x, hxA⟩) hp (hfp ⟨x, hxA⟩)
    apply hTD
    exact ZFSet.mem_range.mpr ⟨⟨x, hxA⟩, heq.symm⟩


end OperationalUniverses.ConcreteZF.ConstructibleReflection

namespace OperationalUniverses.ConcreteZF.Constructibility

open FormulaCompiler

universe u

/-- The independent semantic constructible universe satisfies explicit ZF
axioms and the full first-order Separation and Replacement schemes. -/
theorem constructible_is_ZFClass : TransitiveZFClass Constructible.{u} where
  transitive := constructible_transitive
  extensionality := by
    intro a b ha hb h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact (h z (constructible_transitive ha hz)).mp hz
    · intro hz
      exact (h z (constructible_transitive hb hz)).mpr hz
  empty := empty_constructible
  pairing := fun _ _ ha hb => constructible_unorderedPair ha hb
  unionSet := fun _ ha => constructible_sUnion ha
  powerSet := ConstructibleReflection.relative_powerset
  infinity := ⟨ZFSet.omega, omega_constructible,
    ZFSet.omega_zero, fun _ hx => ZFSet.omega_succ hx⟩
  separation := ConstructibleReflection.separation
  replacement := ConstructibleReflection.replacement
  foundation := by
    intro a ha hne
    obtain ⟨b, hb, hmin⟩ := ZFSet.regularity a hne
    exact ⟨b, constructible_transitive ha hb, hb, hmin⟩

theorem constructible_innerModel_properties :
    TransitiveZFClass Constructible.{u} ∧
      ∀ x : ZFSet.{u}, x.IsOrdinal → Constructible x :=
  ⟨constructible_is_ZFClass, fun _ hx => isOrdinal_constructible hx⟩

theorem pairGraph_constructible {a b y : ZFSet.{u}}
    (ha : Constructible a) (hb : Constructible b) (hy : Constructible y) :
    QR.pairGraph.holds QR.zmem Constructible
      (extend y (extend a (fun _ : Fin 1 => b))) ↔ y = QR.pair a b := by
  apply QR.ClassLocal.pairGraph_local
    (fun _ hx _ hz => constructible_transitive hx hz) omega_constructible ha hb hy
  intro z hz
  exact constructible_transitive (constructible_qrPair ha hb) hz

end OperationalUniverses.ConcreteZF.Constructibility
