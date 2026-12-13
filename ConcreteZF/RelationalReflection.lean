import ConcreteZF.OperationalInstance
import ConcreteZF.ReflectionLogic

/-!
# Reflection and Separation in the actual relational universe

Existential witnesses in the class union of the actual relational hierarchy
have stage indices.  Small families of assignments give an ordinal bound on
these indices.  Iterating the bound through omega produces a nonzero limit
stage reflecting the given finite formula.  Binary relational compilation
then proves the full first-order Separation scheme for the class, with no
reflection or Separation hypothesis.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF.RelationalReflection

open FormulaCompiler StageClosure BinaryODBridge
open _root_.ConcreteZF.ReflectionLogic

universe u v

/-! ## The relative finite-fragment argument -/

def RelativeBounds {U : Type v} (mem : U → U → Prop)
    (C D E : U → Prop) : {n : Nat} → Formula n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .member _ _ => True
  | _, .conj p q => RelativeBounds mem C D E p ∧ RelativeBounds mem C D E q
  | _, .neg p => RelativeBounds mem C D E p
  | _, .existsFirst p =>
      (∀ a, TupleIn D a →
        (∃ x, C x ∧ p.holds mem C (extend x a)) →
        ∃ x, E x ∧ p.holds mem C (extend x a)) ∧
      RelativeBounds mem C D E p

theorem relativeBounds_mono {U : Type v} (mem : U → U → Prop)
    {C D E E' : U → Prop} (hEE' : ∀ x, E x → E' x)
    {n : Nat} (p : Formula n) :
    RelativeBounds mem C D E p → RelativeBounds mem C D E' p := by
  induction p with
  | falsum => exact id
  | equal i j => exact id
  | member i j => exact id
  | conj p q ihp ihq => exact fun h => ⟨ihp h.1, ihq h.2⟩
  | neg p ih => exact ih
  | existsFirst p ih =>
    intro h
    refine ⟨?_, ih h.2⟩
    intro a ha hex
    obtain ⟨x, hx, hp⟩ := h.1 a ha hex
    exact ⟨x, hEE' x hx, hp⟩

theorem relativeBounds_union {U : Type v} (mem : U → U → Prop)
    (C : U → Prop) (D : Nat → U → Prop)
    (hmono : ∀ {k l}, k ≤ l → ∀ x, D k x → D l x)
    {n : Nat} (p : Formula n)
    (h : ∀ k, RelativeBounds mem C (D k) (D (k + 1)) p) :
    RelativeBounds mem C (unionDomains D) (unionDomains D) p := by
  induction p with
  | falsum => trivial
  | equal i j => trivial
  | member i j => trivial
  | conj p q ihp ihq => exact ⟨ihp (fun k => (h k).1), ihq (fun k => (h k).2)⟩
  | neg p ih => exact ih h
  | existsFirst p ih =>
    refine ⟨?_, ih (fun k => (h k).2)⟩
    intro a ha hex
    obtain ⟨k, hk⟩ := finite_tuple_in_one_stage D hmono a ha
    obtain ⟨x, hx, hp⟩ := (h k).1 a hk hex
    exact ⟨x, ⟨k + 1, hx⟩, hp⟩

theorem reflects_of_relativeBounds {U : Type v} (mem : U → U → Prop)
    (C D : U → Prop) (hDC : ∀ x, D x → C x)
    {n : Nat} (p : Formula n) (h : RelativeBounds mem C D D p)
    (a : Assignment U n) (ha : TupleIn D a) :
    p.holds mem D a ↔ p.holds mem C a := by
  induction p with
  | falsum => rfl
  | equal i j => rfl
  | member i j => rfl
  | conj p q ihp ihq => exact and_congr (ihp h.1 a ha) (ihq h.2 a ha)
  | neg p ih => exact not_congr (ih h a ha)
  | existsFirst p ih =>
    constructor
    · rintro ⟨x, hx, hp⟩
      exact ⟨x, hDC x hx, (ih h.2 (extend x a)
        (tupleIn_extend_iff.mpr ⟨hx, ha⟩)).mp hp⟩
    · intro hex
      obtain ⟨x, hx, hp⟩ := h.1 a ha hex
      exact ⟨x, hx, (ih h.2 (extend x a)
        (tupleIn_extend_iff.mpr ⟨hx, ha⟩)).mpr hp⟩

/-! ## Actual bounds on witnesses in the relational universe -/

abbrev zmem (x y : ZFSet.{u}) : Prop := x ∈ y

def StagePred (α : Ordinal.{u}) (x : ZFSet.{u}) : Prop := x ∈ R qrOps α

theorem stagePred_mono {α β : Ordinal.{u}} (h : α ≤ β)
    {x : ZFSet.{u}} : StagePred α x → StagePred β x :=
  R_monotone qrOps rfl α β h x

theorem stagePred_global {α : Ordinal.{u}} {x : ZFSet.{u}}
    (hx : StagePred α x) : RelationalUniverse x := ⟨α, hx⟩

abbrev StageAssignment (α : Ordinal.{u}) (n : Nat) :=
  Fin n → (R qrOps α)

abbrev WitnessIndex {n : Nat} (p : Formula (n + 1)) (α : Ordinal.{u}) :=
  {a : StageAssignment α n // ∃ x : ZFSet.{u}, RelationalUniverse x ∧
    p.holds zmem RelationalUniverse (extend x (fun i => (a i).1))}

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
    (hex : ∃ x, RelationalUniverse x ∧ p.holds zmem RelationalUniverse (extend x a)) :
    ∃ x, StagePred (existentialBound p α) x ∧
      p.holds zmem RelationalUniverse (extend x a) := by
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
    RelativeBounds zmem RelationalUniverse (StagePred α)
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
    obtain ⟨β, hβ, hxβ⟩ := (mem_R_limit qrOps _ (reflectingOrdinal_isLimit p α) x).mp hx
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hβ
    exact ⟨k, stagePred_mono hk.le hxβ⟩

theorem reflects_at_reflectingOrdinal {n : Nat} (p : Formula n)
    (α : Ordinal.{u}) (a : Assignment ZFSet.{u} n)
    (ha : TupleIn (StagePred (reflectingOrdinal p α)) a) :
    p.holds zmem (StagePred (reflectingOrdinal p α)) a ↔
      p.holds zmem RelationalUniverse a := by
  apply reflects_of_relativeBounds zmem RelationalUniverse
    (StagePred (reflectingOrdinal p α)) (fun _ => stagePred_global) p ?_ a ha
  rw [← unionStagePred_eq p α]
  exact relativeBounds_union zmem RelationalUniverse
    (fun k => StagePred (stageSequence p α k))
    (fun h _ => stagePred_mono ((stageSequence_strict p α).monotone h)) p
    (fun k => closureBound_spec p (stageSequence p α k))

/-- Every finite formula about the actual relational universe reflects to
arbitrarily high nonzero limit stages of its actual hierarchy. -/
theorem exists_reflecting_limit {n : Nat} (p : Formula n) (α : Ordinal.{u}) :
    ∃ θ : Ordinal.{u}, α < θ ∧ Order.IsSuccLimit θ ∧
      ∀ a : Assignment ZFSet.{u} n, TupleIn (fun x => x ∈ R qrOps θ) a →
        (p.holds zmem (fun x => x ∈ R qrOps θ) a ↔
          p.holds zmem RelationalUniverse a) :=
  ⟨reflectingOrdinal p α, lt_reflectingOrdinal p α,
    reflectingOrdinal_isLimit p α, reflects_at_reflectingOrdinal p α⟩

/-! ## Limit-stage coding and local formula Separation -/

theorem pair_mem_limit_stage {θ : Ordinal.{u}} (hθ : Order.IsSuccLimit θ)
    {a b : ZFSet.{u}} (ha : a ∈ R qrOps θ) (hb : b ∈ R qrOps θ) :
    QR.pair a b ∈ R qrOps θ := by
  obtain ⟨α, hα, haα⟩ := (mem_R_limit qrOps θ hθ a).mp ha
  obtain ⟨β, hβ, hbβ⟩ := (mem_R_limit qrOps θ hθ b).mp hb
  have ha' := R_monotone qrOps rfl α (max α β) (le_max_left _ _) a haα
  have hb' := R_monotone qrOps rfl β (max α β) (le_max_right _ _) b hbβ
  have hp : QR.pair a b ∈ R qrOps (Order.succ (max α β)) :=
    step_contains_pair qrHierarchy (max α β) ha' hb'
  exact R_monotone qrOps rfl _ θ (hθ.succ_lt (max_lt hα hβ)).le _ hp

theorem empty_mem_limit_stage {θ : Ordinal.{u}} (hθ : Order.IsSuccLimit θ) :
    (∅ : ZFSet.{u}) ∈ R qrOps θ := by
  have he : (∅ : ZFSet.{u}) ∈ R qrOps (Order.succ 0) :=
    (qrHierarchy.stage_succ 0 ∅).mpr RelGenerated.empty
  exact R_monotone qrOps rfl _ θ (Order.succ_le_iff.mpr hθ.pos) _ he

/-- A parameter section of any formula is an actual finitely generated set.
This is the full-set version of the earlier singleton compiler endpoint. -/
theorem relGenerated_formula_section {U : Type v} {ops : SetOps U}
    (sem : FaithfulSetSemantics ops) (X d : U) (hd : ops.mem d X)
    (hpair : ∀ {a b}, ops.mem a X → ops.mem b X → ops.mem (ops.pair a b) X)
    {n : Nat} (p : Formula (n + 1)) (params : Assignment U n)
    (hparams : TupleIn (elements ops X) params) :
    ∃ S, RelGenerated ops X S ∧ ∀ x,
      ops.mem x S ↔ ops.mem x X ∧ p.holds ops.mem (elements ops X) (extend x params) := by
  let C := Represented ops (RelGenerated ops X)
  have hC := represented_closed sem (relGenerated_binaryClosed ops X)
  have hX : C (elements ops X) := ⟨X, base_set ops X, rfl⟩
  have hdset : C (BinaryLowering.one d) :=
    (represented_singleton_iff sem d).mpr (RelGenerated.singleton hd)
  have hp : C (Relational.encodeRel ops.pair
      (Relational.fstProj ops.pair (elements ops X))) :=
    ⟨ops.proj1 X, RelGenerated.proj1, sem.proj1_elements X⟩
  have hq : C (Relational.encodeRel ops.pair
      (Relational.sndProj ops.pair (elements ops X))) :=
    ⟨ops.proj2 X, RelGenerated.proj2, sem.proj2_elements X⟩
  have hE : C (Relational.encodeRel ops.pair
      (BinaryLowering.ambientMembership ops.mem (elements ops X))) :=
    ⟨ops.membershipRel X, RelGenerated.membershipRel, sem.membershipRel_elements X⟩
  have hs := BinaryLowering.binarySection_mem hC hX
    (BinaryLowering.lower_mem sem.pair_injective ops.mem hC hX hdset hd hpair
      hp hq hE (compile p)) hdset params
    (fun i => (represented_singleton_iff sem (params i)).mpr
      (RelGenerated.singleton (hparams i)))
  rw [BinaryLowering.binarySection_correct sem.pair_injective] at hs
  obtain ⟨S, hS, hsection⟩ := hs
  refine ⟨S, hS, ?_⟩
  intro x
  have h := congrFun hsection x
  exact (Iff.of_eq h).trans (compiled_section_iff ops.mem (elements ops X) p params hparams x)

/-! ## Full first-order Separation in the class union -/

/-- The actual relational universe satisfies every instance of Separation
for formulas whose quantifiers range over that same universe. -/
theorem separation {n : Nat} (p : Formula (n + 1))
    (params : Assignment ZFSet.{u} n) (hparams : TupleIn RelationalUniverse params)
    (A : ZFSet.{u}) (hA : RelationalUniverse A) :
    RelationalUniverse (ZFSet.sep
      (fun x => p.holds zmem RelationalUniverse (extend x params)) A) := by
  obtain ⟨α, hα⟩ := hierarchy_stageBounded qrOps rfl A
    (fun _ hx => relationalUniverse_transitive hA hx)
  choose inds hinds using hparams
  let β : Ordinal.{u} := ⨆ i : Fin n, inds i
  obtain ⟨θ, hθ, hlimit, hreflect⟩ := exists_reflecting_limit p (max α β)
  have hAθ : ∀ x, x ∈ A → x ∈ R qrOps θ := by
    intro x hx
    exact R_monotone qrOps rfl α θ ((le_max_left _ _).trans hθ.le) x (hα x hx)
  have hparamsθ : TupleIn (elements qrOps (R qrOps θ)) params := by
    intro i
    exact R_monotone qrOps rfl (inds i) θ
      ((Ordinal.le_iSup inds i).trans ((le_max_right α β).trans hθ.le))
      (params i) (hinds i)
  obtain ⟨S, hS, hSdef⟩ := relGenerated_formula_section qrPairCoding.faithfulSemantics
    (R qrOps θ) ∅ (empty_mem_limit_stage hlimit) (pair_mem_limit_stage hlimit)
    p params hparamsθ
  have hSC : RelationalUniverse S :=
    ⟨Order.succ θ, (qrHierarchy.stage_succ θ S).mpr hS⟩
  have hi : RelationalUniverse (qrOps.intersection A S) :=
    global_intersection qrHierarchy (hierarchy_directed qrOps rfl) hA hSC
  have heq : qrOps.intersection A S = ZFSet.sep
      (fun x => p.holds zmem RelationalUniverse (extend x params)) A := by
    apply ZFSet.ext
    intro x
    change x ∈ A ∩ S ↔ _
    rw [ZFSet.mem_inter, ZFSet.mem_sep]
    constructor
    · rintro ⟨hxA, hxS⟩
      have hsx := (hSdef x).mp hxS
      exact ⟨hxA, (hreflect (extend x params)
        (tupleIn_extend_iff.mpr ⟨hAθ x hxA, hparamsθ⟩)).mp hsx.2⟩
    · rintro ⟨hxA, hp⟩
      refine ⟨hxA, (hSdef x).mpr ⟨hAθ x hxA, ?_⟩⟩
      exact (hreflect (extend x params)
        (tupleIn_extend_iff.mpr ⟨hAθ x hxA, hparamsθ⟩)).mpr hp
  exact heq ▸ hi

end OperationalUniverses.ConcreteZF.RelationalReflection
