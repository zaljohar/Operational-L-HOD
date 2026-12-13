import ConcreteZF.QRClassLocal
import ConcreteZF.QRRank
import ConcreteZF.ConstructibleQRDecoding

/-!
# Finite graph infrastructure for operational derivations

Natural indices are the actual finite von Neumann ordinals. Values in a set
graph are represented by actual Quine–Rosser pairs. The graph-membership
formula is finite first-order syntax, with a correctness theorem for every
transitive class containing omega and closed under the pairing operation.
-/

noncomputable section
open scoped ZFSet

namespace OperationalUniverses.ConcreteZF.FiniteTrace

open FormulaCompiler SetOperationDefinability DefinableClosure

universe u

attribute [local instance] Classical.allZFSetDefinable

theorem natSet_injective : Function.Injective (QR.natSet.{u}) := by
  intro i j h
  have hr := congrArg ZFSet.rank h
  simpa only [QR.rank_natSet, Nat.cast_inj] using hr

theorem natSet_mem_natSet (i j : Nat) : QR.natSet.{u} i ∈ QR.natSet j ↔ i < j := by
  induction j with
  | zero => simp only [QR.natSet, ZFSet.notMem_empty, Nat.not_lt_zero]
  | succ j ih =>
    change QR.natSet i ∈ insert (QR.natSet j) (QR.natSet j) ↔ i < j + 1
    rw [ZFSet.mem_insert_iff, natSet_injective.eq_iff, ih]
    omega

theorem mem_natSet_iff (x : ZFSet.{u}) (n : Nat) :
    x ∈ QR.natSet n ↔ ∃ i : Fin n, x = QR.natSet i.val := by
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := QR.mem_natSet_finite n hx
    exact ⟨⟨i, (natSet_mem_natSet i n).mp hx⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (natSet_mem_natSet i.val n).mpr i.isLt

def valueFormula : Formula 3 :=
  .existsFirst (.conj (pairAt QR.pairGraph 0 2 3) (.member 0 1))

def valueAt {n : Nat} (trace index value : Fin n) : Formula n :=
  rename (Fin.cases trace (Fin.cases index (fun _ => value))) valueFormula

theorem pairAt_class {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C) (hω : C ZFSet.omega)
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    {n : Nat} (out left right : Fin n) (v : Assignment ZFSet.{u} n)
    (ho : C (v out)) (hl : C (v left)) (hr : C (v right)) :
    (pairAt QR.pairGraph out left right).holds QR.zmem C v ↔
      v out = QR.pair (v left) (v right) := by
  unfold pairAt
  rw [rename_holds]
  have heq : (fun i => v (Fin.cases out (Fin.cases left (fun _ => right)) i)) =
      extend (v out) (extend (v left) (fun _ : Fin 1 => v right)) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [heq]
  apply QR.ClassLocal.pairGraph_local (fun _ hx _ hz => htrans hx hz) hω hl hr ho
  intro z hz
  exact htrans (hpair _ _ hl hr) hz

theorem valueFormula_class {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C) (hω : C ZFSet.omega)
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    (v : Assignment ZFSet.{u} 3)
    (hT : C (v 0)) (hi : C (v 1)) (hx : C (v 2)) :
    valueFormula.holds QR.zmem C v ↔ QR.pair (v 1) (v 2) ∈ v 0 := by
  simp only [valueFormula, Formula.holds]
  constructor
  · rintro ⟨p, hpC, hg, hpT⟩
    have heq : p = QR.pair (v 1) (v 2) :=
      (pairAt_class htrans hω hpair 0 2 3 (extend p v) hpC hi hx).mp hg
    exact heq ▸ hpT
  · intro hm
    have hpC := htrans hT hm
    exact ⟨QR.pair (v 1) (v 2), hpC,
      (pairAt_class htrans hω hpair 0 2 3 _ hpC hi hx).mpr rfl, hm⟩

theorem valueAt_class {C : ZFSet.{u} → Prop}
    (htrans : Hereditary.TransitiveClass QR.zmem C) (hω : C ZFSet.omega)
    (hpair : ∀ a b, C a → C b → C (QR.pair a b))
    {n : Nat} (trace index value : Fin n) (v : Assignment ZFSet.{u} n)
    (hT : C (v trace)) (hi : C (v index)) (hx : C (v value)) :
    (valueAt trace index value).holds QR.zmem C v ↔
      QR.pair (v index) (v value) ∈ v trace := by
  unfold valueAt
  rw [rename_holds]
  exact valueFormula_class htrans hω hpair _ hT hi hx

theorem valueAt_relational {n : Nat} (trace index value : Fin n)
    (v : Assignment ZFSet.{u} n) (hT : RelationalUniverse (v trace))
    (hi : RelationalUniverse (v index)) (hx : RelationalUniverse (v value)) :
    (valueAt trace index value).holds QR.zmem RelationalUniverse v ↔
      QR.pair (v index) (v value) ∈ v trace := by
  exact valueAt_class relationalUniverse_transitive RelationalReflection.omega_mem_relationalUniverse
    (fun a b ha hb => StageClosure.global_point_pair qrHierarchy
      (hierarchy_directed qrOps rfl) ha hb) trace index value v hT hi hx

theorem range_fin_zero (f : Fin 0 → ZFSet.{u}) : ZFSet.range f = ∅ := by
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_range, Set.mem_range, ZFSet.notMem_empty, iff_false]
  rintro ⟨i, _⟩
  exact Fin.elim0 i

theorem range_fin_succ {n : Nat} (f : Fin (n + 1) → ZFSet.{u}) :
    ZFSet.range f = insert (f 0) (ZFSet.range (fun i : Fin n => f i.succ)) := by
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_range, Set.mem_range, ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

theorem finiteRange_class {C : ZFSet.{u} → Prop}
    (hempty : C ∅) (hinsert : ∀ x A, C x → C A → C (insert x A))
    {n : Nat} (f : Fin n → ZFSet.{u}) (hf : ∀ i, C (f i)) : C (ZFSet.range f) := by
  induction n with
  | zero => simpa only [range_fin_zero] using hempty
  | succ n ih =>
    rw [range_fin_succ]
    exact hinsert _ _ (hf 0) (ih _ (fun i => hf i.succ))

theorem finiteRange_relational {n : Nat} (f : Fin n → ZFSet.{u})
    (hf : ∀ i, RelationalUniverse (f i)) : RelationalUniverse (ZFSet.range f) := by
  apply finiteRange_class (C := RelationalUniverse) ?_ ?_ f hf
  · exact finite_in_relationalUniverse ∅ QR.finite_empty
  · intro x A hx hA
    have hs : RelationalUniverse ({x} : ZFSet.{u}) :=
      StageClosure.global_singleton qrHierarchy hx
    have hu : RelationalUniverse (({x} : ZFSet.{u}) ∪ A) :=
      StageClosure.global_binaryUnion qrHierarchy (hierarchy_directed qrOps rfl) hs hA
    have heq : ({x} : ZFSet.{u}) ∪ A = insert x A := by
      apply ZFSet.ext
      intro z
      simp only [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_insert_iff]
    exact heq ▸ hu

def finiteUnion {n : Nat} (f : Fin n → ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ ZFSet.range f

theorem mem_finiteUnion {n : Nat} (f : Fin n → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ finiteUnion f ↔ ∃ i, z ∈ f i := by
  rw [finiteUnion, ZFSet.mem_sUnion]
  simp only [ZFSet.mem_range, Set.mem_range]
  constructor
  · rintro ⟨A, ⟨i, rfl⟩, hz⟩
    exact ⟨i, hz⟩
  · rintro ⟨i, hz⟩
    exact ⟨f i, ⟨i, rfl⟩, hz⟩

end OperationalUniverses.ConcreteZF.FiniteTrace
