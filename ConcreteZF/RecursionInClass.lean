import ConcreteZF.RelationalZF
import ConcreteZF.QRClassLocal

/-!
# Absolute ordinal recursion inside an explicit transitive ZF class

A first-order graph for the successor operation and its closure/absoluteness
on the class suffice to collect the actual transfinite hierarchy. The proof
simultaneously constructs every stage and its entire initial history graph.
Only the displayed first-order Replacement scheme is used for collection.
-/

noncomputable section

namespace OperationalUniverses.ConcreteZF

open FormulaCompiler DefinableClosure SetOperationDefinability

universe u

structure ClassRecursion (C : ZFSet.{u} → Prop) where
  model : TransitiveZFClass C
  ordinal_mem : ∀ α : Ordinal.{u}, C (ordinalSet α)
  pair_mem : ∀ a b, C a → C b → C (QR.pair a b)
  pairGraph_correct : ∀ a b y, C a → C b → C y →
    (QR.pairGraph.holds QR.zmem C (extend y (extend a (fun _ : Fin 1 => b))) ↔
      y = QR.pair a b)
  step : ZFSet.{u} → ZFSet.{u}
  stepGraph : Formula 2
  step_mem : ∀ x, C x → C (step x)
  stepGraph_correct : ∀ x y, C x → C y →
    (stepGraph.holds QR.zmem C (extend y (fun _ : Fin 1 => x)) ↔ y = step x)
  stage : Ordinal.{u} → ZFSet.{u}
  stage_recursion : ∀ α z, z ∈ stage α ↔ ∃ β < α, z ∈ step (stage β)

namespace ClassRecursion

variable {C : ZFSet.{u} → Prop} (d : ClassRecursion C)

 include d in
 theorem pairAt_correct {n : Nat} (out left right : Fin n)
    (v : Assignment ZFSet.{u} n) (ho : C (v out))
    (hl : C (v left)) (hr : C (v right)) :
    (pairAt QR.pairGraph out left right).holds QR.zmem C v ↔
      v out = QR.pair (v left) (v right) := by
  unfold pairAt
  rw [rename_holds]
  have heq : (fun i => v (Fin.cases out (Fin.cases left (fun _ => right)) i)) =
      extend (v out) (extend (v left) (fun _ : Fin 1 => v right)) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [heq]
  exact d.pairGraph_correct _ _ _ hl hr ho

 def valueFormula {n : Nat} (f k v : Fin n) : Formula n :=
  .existsFirst (.conj (pairAt QR.pairGraph 0 k.succ v.succ) (.member 0 f.succ))

 include d in
 theorem value_holds {n : Nat} (f k v : Fin n) (env : Assignment ZFSet.{u} n)
    (hk : C (env k)) (hv : C (env v)) :
    (valueFormula f k v).holds QR.zmem C env ↔ QR.pair (env k) (env v) ∈ env f := by
  simp only [valueFormula, Formula.holds]
  constructor
  · rintro ⟨t, ht, hp, htf⟩
    have he : t = QR.pair (env k) (env v) :=
      (d.pairAt_correct 0 k.succ v.succ _ ht hk hv).mp hp
    exact he ▸ htf
  · intro h
    have hpc := d.pair_mem _ _ hk hv
    exact ⟨QR.pair (env k) (env v), hpc,
      (d.pairAt_correct 0 k.succ v.succ _ hpc hk hv).mpr rfl, h⟩

 def underFormula {n : Nat} (k a : Fin n) : Formula n :=
  QR.orFormula (.member k a) (.equal k a)

 theorem under_holds {n : Nat} (k a : Fin n) (env : Assignment ZFSet.{u} n) :
    (underFormula k a).holds QR.zmem C env ↔ env k ∈ env a ∨ env k = env a := by
  rw [underFormula, LocalFormula.or_holds]
  rfl

 def stepMemberFormula (p : Formula 2) {n : Nat} (z x : Fin n) : Formula n :=
  .existsFirst (.conj (QR.unaryAt p 0 x.succ) (.member z.succ 0))

 theorem stepMember_holds {n : Nat} (z x : Fin n) (env : Assignment ZFSet.{u} n)
    (hx : C (env x)) :
    (stepMemberFormula d.stepGraph z x).holds QR.zmem C env ↔ env z ∈ d.step (env x) := by
  simp only [stepMemberFormula, Formula.holds, LocalFormula.unaryAt_holds]
  constructor
  · rintro ⟨s, hs, hp, hz⟩
    have he := (d.stepGraph_correct (env x) s hx hs).mp hp
    exact he ▸ hz
  · intro hz
    have hs := d.step_mem _ hx
    exact ⟨d.step (env x), hs,
      (d.stepGraph_correct (env x) (d.step (env x)) hx hs).mpr rfl, hz⟩

 def totalFormula {n : Nat} (f a : Fin n) : Formula n :=
  forallFormula (QR.impFormula (underFormula 0 a.succ)
    (.existsFirst (valueFormula f.succ.succ (0 : Fin (n + 1)).succ 0)))

 def stepFormula (p : Formula 2) {n : Nat} (f k v : Fin n) : Formula n :=
  forallFormula (iffFormula (.member 0 v.succ)
    (.existsFirst (.conj (.member 0 k.succ.succ)
      (.existsFirst (.conj
        (valueFormula f.succ.succ.succ (0 : Fin (n + 2)).succ 0)
        (stepMemberFormula p (0 : Fin (n + 1)).succ.succ 0))))))

 def recursionFormula (p : Formula 2) {n : Nat} (f a : Fin n) : Formula n :=
  forallFormula (forallFormula (QR.impFormula
    (.conj (underFormula (0 : Fin (n + 1)).succ a.succ.succ)
      (valueFormula f.succ.succ (0 : Fin (n + 1)).succ 0))
    (stepFormula p f.succ.succ (0 : Fin (n + 1)).succ 0)))

 def TotalUpTo (f a : ZFSet.{u}) : Prop :=
  ∀ k, C k → k ∈ a ∨ k = a → ∃ v, C v ∧ QR.pair k v ∈ f

 def StepAt (f k v : ZFSet.{u}) : Prop :=
  ∀ z, C z → (z ∈ v ↔ ∃ l, C l ∧ l ∈ k ∧ ∃ w, C w ∧
    QR.pair l w ∈ f ∧ z ∈ d.step w)

 def RecursionUpTo (f a : ZFSet.{u}) : Prop :=
  ∀ k, C k → ∀ v, C v → (k ∈ a ∨ k = a) → QR.pair k v ∈ f → d.StepAt f k v

 include d in
 theorem total_holds {n : Nat} (f a : Fin n) (env : Assignment ZFSet.{u} n) :
    (totalFormula f a).holds QR.zmem C env ↔ TotalUpTo (C := C) (env f) (env a) := by
  simp only [totalFormula, LocalFormula.forall_holds, LocalFormula.imp_holds,
    under_holds, Formula.holds]
  constructor
  · intro h k hk hka
    obtain ⟨v, hv, hp⟩ := h k hk hka
    exact ⟨v, hv, (d.value_holds f.succ.succ 1 0 _ hk hv).mp hp⟩
  · intro h k hk hka
    obtain ⟨v, hv, hp⟩ := h k hk hka
    exact ⟨v, hv, (d.value_holds f.succ.succ 1 0 _ hk hv).mpr hp⟩

 theorem step_holds {n : Nat} (f k v : Fin n) (env : Assignment ZFSet.{u} n) :
    (stepFormula d.stepGraph f k v).holds QR.zmem C env ↔
      d.StepAt (env f) (env k) (env v) := by
  simp only [stepFormula, LocalFormula.forall_holds, LocalFormula.iff_holds,
    Formula.holds]
  constructor
  · intro h z hz
    constructor
    · intro hzv
      obtain ⟨l, hl, hlk, w, hw, hp, hs⟩ := (h z hz).mp hzv
      exact ⟨l, hl, hlk, w, hw,
        (d.value_holds f.succ.succ.succ 1 0 _ hl hw).mp hp,
        (d.stepMember_holds 2 0 _ hw).mp hs⟩
    · rintro ⟨l, hl, hlk, w, hw, hp, hs⟩
      apply (h z hz).mpr
      exact ⟨l, hl, hlk, w, hw,
        (d.value_holds f.succ.succ.succ 1 0 _ hl hw).mpr hp,
        (d.stepMember_holds 2 0 _ hw).mpr hs⟩
  · intro h z hz
    constructor
    · intro hzv
      obtain ⟨l, hl, hlk, w, hw, hp, hs⟩ := (h z hz).mp hzv
      exact ⟨l, hl, hlk, w, hw,
        (d.value_holds f.succ.succ.succ 1 0 _ hl hw).mpr hp,
        (d.stepMember_holds 2 0 _ hw).mpr hs⟩
    · rintro ⟨l, hl, hlk, w, hw, hp, hs⟩
      apply (h z hz).mpr
      exact ⟨l, hl, hlk, w, hw,
        (d.value_holds f.succ.succ.succ 1 0 _ hl hw).mp hp,
        (d.stepMember_holds 2 0 _ hw).mp hs⟩

 theorem recursion_holds {n : Nat} (f a : Fin n) (env : Assignment ZFSet.{u} n) :
    (recursionFormula d.stepGraph f a).holds QR.zmem C env ↔
      d.RecursionUpTo (env f) (env a) := by
  simp only [recursionFormula, LocalFormula.forall_holds, LocalFormula.imp_holds,
    Formula.holds, under_holds, d.step_holds]
  constructor
  · intro h k hk v hv hka hp
    exact h k hk v hv ⟨hka, (d.value_holds f.succ.succ 1 0 _ hk hv).mpr hp⟩
  · intro h k hk v hv hp
    exact h k hk v hv hp.1 ((d.value_holds f.succ.succ 1 0 _ hk hv).mp hp.2)

 def stageFormula (p : Formula 2) : Formula 2 :=
  .existsFirst (.conj (totalFormula 0 2)
    (.conj (recursionFormula p 0 2) (valueFormula 0 2 1)))

 theorem stageFormula_holds (y a : ZFSet.{u}) (hy : C y) (ha : C a) :
    (stageFormula d.stepGraph).holds QR.zmem C (extend y (fun _ : Fin 1 => a)) ↔
      ∃ f, C f ∧ TotalUpTo (C := C) f a ∧ d.RecursionUpTo f a ∧ QR.pair a y ∈ f := by
  simp only [stageFormula, Formula.holds, d.total_holds, d.recursion_holds]
  constructor
  · rintro ⟨f, hf, ht, hr, hp⟩
    exact ⟨f, hf, ht, hr, (d.value_holds 0 2 1 _ ha hy).mp hp⟩
  · rintro ⟨f, hf, ht, hr, hp⟩
    exact ⟨f, hf, ht, hr, (d.value_holds 0 2 1 _ ha hy).mpr hp⟩

/-! ## Actual initial-history sets and uniqueness -/

 def history (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun β : Set.Iio (Order.succ α) =>
    QR.pair (ordinalSet β.1) (d.stage β.1))

 theorem mem_history (α : Ordinal.{u}) (z : ZFSet.{u}) :
    z ∈ d.history α ↔ ∃ β ≤ α, z = QR.pair (ordinalSet β) (d.stage β) := by
  rw [history, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨β, hβ⟩, he⟩
    exact ⟨β, Order.lt_succ_iff.mp hβ, he.symm⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨⟨β, Order.lt_succ_iff.mpr hβ⟩, rfl⟩

 theorem pair_mem_history (α : Ordinal.{u}) (k v : ZFSet.{u}) :
    QR.pair k v ∈ d.history α ↔ ∃ β ≤ α, k = ordinalSet β ∧ v = d.stage β := by
  rw [d.mem_history]
  constructor
  · rintro ⟨β, hβ, hp⟩
    obtain ⟨hk, hv⟩ := QR.pair_injective hp
    exact ⟨β, hβ, hk, hv⟩
  · rintro ⟨β, hβ, rfl, rfl⟩
    exact ⟨β, hβ, rfl⟩

 theorem under_ordinalSet_iff (k : ZFSet.{u}) (α : Ordinal.{u}) :
    k ∈ ordinalSet α ∨ k = ordinalSet α ↔ ∃ β ≤ α, k = ordinalSet β := by
  constructor
  · rintro (hk | hk)
    · obtain ⟨β, hβ, he⟩ := (mem_ordinalSet k α).mp hk
      exact ⟨β, hβ.le, he⟩
    · exact ⟨α, le_rfl, hk⟩
  · rintro ⟨β, hβ, rfl⟩
    rcases lt_or_eq_of_le hβ with h | h
    · exact Or.inl ((ordinalSet_mem_ordinalSet β α).mpr h)
    · exact Or.inr (congrArg ordinalSet h)

 theorem history_total (α : Ordinal.{u})
    (hstage : ∀ β ≤ α, C (d.stage β)) :
    TotalUpTo (C := C) (d.history α) (ordinalSet α) := by
  intro k _ hk
  obtain ⟨β, hβ, rfl⟩ := (under_ordinalSet_iff k α).mp hk
  exact ⟨d.stage β, hstage β hβ,
    (d.pair_mem_history α _ _).mpr ⟨β, hβ, rfl, rfl⟩⟩

 theorem history_recursion (α : Ordinal.{u})
    (hstage : ∀ β ≤ α, C (d.stage β)) :
    d.RecursionUpTo (d.history α) (ordinalSet α) := by
  intro k _ v _ _ hkv
  obtain ⟨β, hβα, rfl, rfl⟩ := (d.pair_mem_history α k v).mp hkv
  intro z _
  rw [d.stage_recursion]
  constructor
  · rintro ⟨γ, hγβ, hz⟩
    exact ⟨ordinalSet γ, d.ordinal_mem γ,
      (ordinalSet_mem_ordinalSet γ β).mpr hγβ,
      d.stage γ, hstage γ (hγβ.le.trans hβα),
      (d.pair_mem_history α _ _).mpr ⟨γ, hγβ.le.trans hβα, rfl, rfl⟩, hz⟩
  · rintro ⟨l, _, hl, w, _, hlw, hz⟩
    obtain ⟨γ, _, rfl, rfl⟩ := (d.pair_mem_history α l w).mp hlw
    exact ⟨γ, (ordinalSet_mem_ordinalSet γ β).mp hl, hz⟩

/-- Uniqueness needs no assumption that the actual stage values lie in C.
A total internal history supplies each shorter value as an element of C. -/
 theorem recursion_unique (α : Ordinal.{u}) (f : ZFSet.{u})
    (htotal : TotalUpTo (C := C) f (ordinalSet α))
    (hrec : d.RecursionUpTo f (ordinalSet α)) :
    ∀ β ≤ α, ∀ v, C v → QR.pair (ordinalSet β) v ∈ f → v = d.stage β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβα v hvC hv
    have hs := hrec (ordinalSet β) (d.ordinal_mem β) v hvC
      ((under_ordinalSet_iff _ α).mpr ⟨β, hβα, rfl⟩) hv
    apply ZFSet.ext
    intro z
    constructor
    · intro hzv
      obtain ⟨l, _, hl, w, hwC, hlw, hz⟩ :=
        (hs z (d.model.transitive hvC hzv)).mp hzv
      obtain ⟨γ, hγβ, rfl⟩ := (mem_ordinalSet l β).mp hl
      have hw := ih γ hγβ (hγβ.le.trans hβα) w hwC hlw
      exact (d.stage_recursion β z).mpr ⟨γ, hγβ, hw ▸ hz⟩
    · intro hzβ
      obtain ⟨γ, hγβ, hz⟩ := (d.stage_recursion β z).mp hzβ
      have hγα := hγβ.le.trans hβα
      obtain ⟨w, hwC, hw⟩ := htotal (ordinalSet γ) (d.ordinal_mem γ)
        ((under_ordinalSet_iff _ α).mpr ⟨γ, hγα, rfl⟩)
      have hwe := ih γ hγβ hγα w hwC hw
      have hzw : z ∈ d.step w := hwe.symm ▸ hz
      have hzC := d.model.transitive (d.step_mem w hwC) hzw
      exact (hs z hzC).mpr ⟨ordinalSet γ, d.ordinal_mem γ,
        (ordinalSet_mem_ordinalSet γ β).mpr hγβ, w, hwC, hw, hzw⟩

 theorem stageFormula_sound (α : Ordinal.{u}) (y : ZFSet.{u}) (hy : C y)
    (hp : (stageFormula d.stepGraph).holds QR.zmem C
      (extend y (fun _ : Fin 1 => ordinalSet α))) : y = d.stage α := by
  obtain ⟨f, _, ht, hr, hfy⟩ := (d.stageFormula_holds y (ordinalSet α) hy (d.ordinal_mem α)).mp hp
  exact d.recursion_unique α f ht hr α le_rfl y hy hfy

 theorem stageFormula_complete (α : Ordinal.{u})
    (hstage : ∀ β ≤ α, C (d.stage β)) (hhist : C (d.history α)) :
    (stageFormula d.stepGraph).holds QR.zmem C
      (extend (d.stage α) (fun _ : Fin 1 => ordinalSet α)) := by
  apply (d.stageFormula_holds (d.stage α) (ordinalSet α)
    (hstage α le_rfl) (d.ordinal_mem α)).mpr
  exact ⟨d.history α, hhist, d.history_total α hstage,
    d.history_recursion α hstage, (d.pair_mem_history α _ _).mpr ⟨α, le_rfl, rfl, rfl⟩⟩

/-! ## First-order formulas for collecting earlier values and graph points -/

 def stepValueFormula (p : Formula 2) : Formula 2 :=
  .existsFirst (.conj (QR.unaryAt (stageFormula p) 0 2) (QR.unaryAt p 1 0))

 theorem stepValueFormula_sound (α : Ordinal.{u}) (y : ZFSet.{u}) (hy : C y)
    (hp : (stepValueFormula d.stepGraph).holds QR.zmem C
      (extend y (fun _ : Fin 1 => ordinalSet α))) : y = d.step (d.stage α) := by
  simp only [stepValueFormula, Formula.holds, LocalFormula.unaryAt_holds] at hp
  obtain ⟨w, hw, hstage, hstep⟩ := hp
  have hew := d.stageFormula_sound α w hw hstage
  have hey := (d.stepGraph_correct w y hw hy).mp hstep
  exact hey.trans (congrArg d.step hew)

 theorem stepValueFormula_complete (α : Ordinal.{u})
    (hstage : ∀ β ≤ α, C (d.stage β)) (hhist : C (d.history α)) :
    (stepValueFormula d.stepGraph).holds QR.zmem C
      (extend (d.step (d.stage α)) (fun _ : Fin 1 => ordinalSet α)) := by
  simp only [stepValueFormula, Formula.holds, LocalFormula.unaryAt_holds]
  exact ⟨d.stage α, hstage α le_rfl, d.stageFormula_complete α hstage hhist,
    (d.stepGraph_correct (d.stage α) (d.step (d.stage α))
      (hstage α le_rfl) (d.step_mem _ (hstage α le_rfl))).mpr rfl⟩

 def pointValueFormula (p : Formula 2) : Formula 2 :=
  .existsFirst (.conj (QR.unaryAt (stageFormula p) 0 2) (pairAt QR.pairGraph 1 2 0))

 theorem pointValueFormula_sound (α : Ordinal.{u}) (y : ZFSet.{u}) (hy : C y)
    (hp : (pointValueFormula d.stepGraph).holds QR.zmem C
      (extend y (fun _ : Fin 1 => ordinalSet α))) :
    y = QR.pair (ordinalSet α) (d.stage α) := by
  simp only [pointValueFormula, Formula.holds, LocalFormula.unaryAt_holds] at hp
  obtain ⟨w, hw, hstage, hpair⟩ := hp
  have hew := d.stageFormula_sound α w hw hstage
  have hey : y = QR.pair (ordinalSet α) w :=
    (d.pairAt_correct 1 2 0 _ hy (d.ordinal_mem α) hw).mp hpair
  exact hey.trans (congrArg (QR.pair (ordinalSet α)) hew)

 theorem pointValueFormula_complete (α : Ordinal.{u})
    (hstage : ∀ β ≤ α, C (d.stage β)) (hhist : C (d.history α)) :
    (pointValueFormula d.stepGraph).holds QR.zmem C
      (extend (QR.pair (ordinalSet α) (d.stage α)) (fun _ : Fin 1 => ordinalSet α)) := by
  simp only [pointValueFormula, Formula.holds, LocalFormula.unaryAt_holds]
  refine ⟨d.stage α, hstage α le_rfl, d.stageFormula_complete α hstage hhist, ?_⟩
  exact (d.pairAt_correct 1 2 0 _
    (d.pair_mem _ _ (d.ordinal_mem α) (hstage α le_rfl))
    (d.ordinal_mem α) (hstage α le_rfl)).mpr rfl

/-! ## Collecting actual ordinal images with the explicit Replacement scheme -/

 def noParams : Assignment ZFSet.{u} 0 := fun i => Fin.elim0 i

 @[simp] theorem extend_noParams (x : ZFSet.{u}) :
    extend x noParams = (fun _ : Fin 1 => x) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

 include d in
 theorem collect_ordinal_image (p : Formula 2) (f : Ordinal.{u} → ZFSet.{u})
    (α : Ordinal.{u}) (hf : ∀ β < α, C (f β))
    (hp : ∀ β < α, p.holds QR.zmem C (extend (f β) (fun _ : Fin 1 => ordinalSet β)))
    (hs : ∀ β < α, ∀ y, C y →
      p.holds QR.zmem C (extend y (fun _ : Fin 1 => ordinalSet β)) → y = f β) :
    ∃ B, C B ∧ ∀ y, y ∈ B ↔ ∃ β < α, y = f β := by
  obtain ⟨B, hBC, hB⟩ := d.model.replacement p noParams
    (fun i => Fin.elim0 i) (ordinalSet α) (d.ordinal_mem α) (by
      intro x hx
      obtain ⟨β, hβα, rfl⟩ := (mem_ordinalSet x α).mp hx
      refine ⟨f β, hf β hβα, ?_⟩
      simpa only [extend_noParams] using hp β hβα) (by
      intro x hx y z hy hz hpy hpz
      obtain ⟨β, hβα, rfl⟩ := (mem_ordinalSet x α).mp hx
      have hey := hs β hβα y hy (by simpa only [extend_noParams] using hpy)
      have hez := hs β hβα z hz (by simpa only [extend_noParams] using hpz)
      exact hey.trans hez.symm)
  refine ⟨B, hBC, ?_⟩
  intro y
  rw [hB]
  constructor
  · rintro ⟨hy, x, hx, hp'⟩
    obtain ⟨β, hβα, rfl⟩ := (mem_ordinalSet x α).mp hx
    exact ⟨β, hβα, hs β hβα y hy (by simpa only [extend_noParams] using hp')⟩
  · rintro ⟨β, hβα, rfl⟩
    refine ⟨hf β hβα, ordinalSet β, (ordinalSet_mem_ordinalSet β α).mpr hβα, ?_⟩
    simpa only [extend_noParams] using hp β hβα

 include d in
 theorem singleton_mem {x : ZFSet.{u}} (hx : C x) : C ({x} : ZFSet.{u}) := by
  have h := d.model.pairing x x hx hx
  have he : ({x, x} : ZFSet.{u}) = {x} := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_pair, ZFSet.mem_singleton, or_self]
  exact he ▸ h

 include d in
 theorem binaryUnion_mem {x y : ZFSet.{u}} (hx : C x) (hy : C y) : C (x ∪ y) := by
  have h := d.model.unionSet ({x, y} : ZFSet.{u}) (d.model.pairing x y hx hy)
  simpa only [ZFSet.sUnion_pair] using h

/-- The simultaneous recursion invariant is an actual stage together with
its complete history through that same ordinal, both members of C. -/
 theorem stage_and_history_mem (α : Ordinal.{u}) :
    C (d.stage α) ∧ C (d.history α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hbefore (β : Ordinal.{u}) (hβα : β < α) :
        ∀ γ ≤ β, C (d.stage γ) := by
      intro γ hγβ
      exact (ih γ (hγβ.trans_lt hβα)).1
    obtain ⟨B, hBC, hB⟩ := d.collect_ordinal_image (stepValueFormula d.stepGraph)
      (fun β => d.step (d.stage β)) α
      (fun β hβ => d.step_mem _ (ih β hβ).1)
      (fun β hβ => d.stepValueFormula_complete β (hbefore β hβ) (ih β hβ).2)
      (fun β _ y hy hp => d.stepValueFormula_sound β y hy hp)
    have hBeq : ZFSet.sUnion B = d.stage α := by
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_sUnion, d.stage_recursion]
      constructor
      · rintro ⟨Y, hYB, hzY⟩
        obtain ⟨β, hβα, rfl⟩ := (hB Y).mp hYB
        exact ⟨β, hβα, hzY⟩
      · rintro ⟨β, hβα, hzβ⟩
        exact ⟨d.step (d.stage β), (hB _).mpr ⟨β, hβα, rfl⟩, hzβ⟩
    have hstage : C (d.stage α) := hBeq ▸ d.model.unionSet B hBC
    obtain ⟨Q, hQC, hQ⟩ := d.collect_ordinal_image (pointValueFormula d.stepGraph)
      (fun β => QR.pair (ordinalSet β) (d.stage β)) α
      (fun β hβ => d.pair_mem _ _ (d.ordinal_mem β) (ih β hβ).1)
      (fun β hβ => d.pointValueFormula_complete β (hbefore β hβ) (ih β hβ).2)
      (fun β _ y hy hp => d.pointValueFormula_sound β y hy hp)
    have hpoint : C (QR.pair (ordinalSet α) (d.stage α)) :=
      d.pair_mem _ _ (d.ordinal_mem α) hstage
    have hU := d.binaryUnion_mem hQC (d.singleton_mem hpoint)
    have hUeq : Q ∪ {QR.pair (ordinalSet α) (d.stage α)} = d.history α := by
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_union, ZFSet.mem_singleton, hQ z, d.mem_history]
      constructor
      · rintro (⟨β, hβα, hz⟩ | hz)
        · exact ⟨β, hβα.le, hz⟩
        · exact ⟨α, le_rfl, hz⟩
      · rintro ⟨β, hβα, hz⟩
        rcases lt_or_eq_of_le hβα with hlt | heq
        · exact Or.inl ⟨β, hlt, hz⟩
        · subst β
          exact Or.inr hz
    exact ⟨hstage, hUeq ▸ hU⟩

 theorem stage_mem (α : Ordinal.{u}) : C (d.stage α) :=
  (d.stage_and_history_mem α).1

 theorem history_mem (α : Ordinal.{u}) : C (d.history α) :=
  (d.stage_and_history_mem α).2

/-- The actual hierarchy is first-order definable over the class itself,
from its actual ordinal parameter, and all stages have been collected. -/
 theorem stageFormula_correct (α : Ordinal.{u}) (y : ZFSet.{u}) (hy : C y) :
    (stageFormula d.stepGraph).holds QR.zmem C
      (extend y (fun _ : Fin 1 => ordinalSet α)) ↔ y = d.stage α := by
  constructor
  · exact d.stageFormula_sound α y hy
  · rintro rfl
    exact d.stageFormula_complete α (fun β _ => d.stage_mem β) (d.history_mem α)

end ClassRecursion
end OperationalUniverses.ConcreteZF
