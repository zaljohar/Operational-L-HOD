import OperationalUniverses.Relations
import OperationalUniverses.FormulaCompiler

/-!
# Lowering finite first-order relations to binary coded operations

Finite tuples use a distinguished end marker and right-nested pair codes.
The ambient domain is assumed to contain the marker and be closed under
pairing.  Coordinate graphs are proved obtainable from the original two
restricted projections.  Formula truth sets are then constructed using only
intersection, relative difference, product, domain, converse, and composition.

No ordinal reflection, constructibility, or OD completeness is assumed or
proved in this file.
-/

namespace OperationalUniverses.BinaryLowering

open OperationalUniverses.Relational
open OperationalUniverses.FormulaCompiler

universe u

def sInter {U : Type u} (A B : Pred U) : Pred U := fun z => A z ∧ B z
def sDiff {U : Type u} (A B : Pred U) : Pred U := fun z => A z ∧ ¬ B z
def one {U : Type u} (d : U) : Pred U := fun z => z = d

def sProduct {U : Type u} (pair : U → U → U) (A B : Pred U) : Pred U :=
  encodeRel pair (fun a b => A a ∧ B b)

def sDomain {U : Type u} (pair : U → U → U) (A : Pred U) : Pred U :=
  domain (decodeSet pair A)

def sConverse {U : Type u} (pair : U → U → U) (A : Pred U) : Pred U :=
  encodeRel pair (converse (decodeSet pair A))

def sCompose {U : Type u} (pair : U → U → U) (A B : Pred U) : Pred U :=
  encodeRel pair (comp (decodeSet pair A) (decodeSet pair B))

def sRange {U : Type u} (pair : U → U → U) (A : Pred U) : Pred U :=
  sDomain pair (sConverse pair A)

structure Closed {U : Type u} (pair : U → U → U) (C : Pred U → Prop) : Prop where
  inter_mem : ∀ {A B}, C A → C B → C (sInter A B)
  diff_mem : ∀ {A B}, C A → C B → C (sDiff A B)
  product_mem : ∀ {A B}, C A → C B → C (sProduct pair A B)
  domain_mem : ∀ {A}, C A → C (sDomain pair A)
  converse_mem : ∀ {A}, C A → C (sConverse pair A)
  compose_mem : ∀ {A B}, C A → C B → C (sCompose pair A B)

theorem encode_at_pair {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (r : Rel U) (a b : U) :
    encodeRel pair r (pair a b) ↔ r a b := by
  constructor
  · rintro ⟨c, d, h, heq⟩
    obtain ⟨rfl, rfl⟩ := hinj heq
    exact h
  · intro h
    exact ⟨a, b, h, rfl⟩

theorem decode_encode {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (r : Rel U) :
    decodeSet pair (encodeRel pair r) = r := by
  funext a b
  exact propext (encode_at_pair hinj r a b)

theorem encode_inter {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (r s : Rel U) :
    encodeRel pair (inter r s) = sInter (encodeRel pair r) (encodeRel pair s) := by
  funext z
  apply propext
  constructor
  · rintro ⟨a, b, ⟨hr, hs⟩, hz⟩
    exact ⟨⟨a, b, hr, hz⟩, ⟨a, b, hs, hz⟩⟩
  · rintro ⟨⟨a, b, hr, hz⟩, ⟨c, d, hs, hz'⟩⟩
    obtain ⟨rfl, rfl⟩ := hinj (hz.symm.trans hz')
    exact ⟨a, b, ⟨hr, hs⟩, hz⟩

theorem graph_inter_mem {U : Type u} {pair : U → U → U}
    {C : Pred U → Prop} (hinj : PairInjective pair) (hC : Closed pair C)
    {r s : Rel U} (hr : C (encodeRel pair r)) (hs : C (encodeRel pair s)) :
    C (encodeRel pair (inter r s)) := by
  rw [encode_inter hinj]
  exact hC.inter_mem hr hs

theorem graph_comp_mem {U : Type u} {pair : U → U → U}
    {C : Pred U → Prop} (hinj : PairInjective pair) (hC : Closed pair C)
    {r s : Rel U} (hr : C (encodeRel pair r)) (hs : C (encodeRel pair s)) :
    C (encodeRel pair (comp r s)) := by
  have h := hC.compose_mem hr hs
  simpa only [sCompose, decode_encode hinj] using h

theorem graph_domain_mem {U : Type u} {pair : U → U → U}
    {C : Pred U → Prop} (hinj : PairInjective pair) (hC : Closed pair C)
    {r : Rel U} (hr : C (encodeRel pair r)) : C (domain r) := by
  have h := hC.domain_mem hr
  simpa only [sDomain, decode_encode hinj] using h

theorem range_iff {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (A : Pred U) (b : U) :
    sRange pair A b ↔ ∃ a, A (pair a b) := by
  change (∃ a, encodeRel pair (converse (decodeSet pair A)) (pair b a)) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (encode_at_pair hinj _ b a).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (encode_at_pair hinj _ b a).mpr ha⟩

/-! ## Right-nested tuple codes -/

def encodeTuple {U : Type u} (pair : U → U → U) (d : U) :
    {n : Nat} → Assignment U n → U
  | 0, _ => d
  | n + 1, v => pair (v 0) (encodeTuple pair d (fun i : Fin n => v i.succ))

def tail {U : Type u} {n : Nat} (v : Assignment U (n + 1)) : Assignment U n :=
  fun i => v i.succ

theorem extend_head_tail {U : Type u} {n : Nat} (v : Assignment U (n + 1)) :
    extend (v 0) (tail v) = v := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem encode_extend {U : Type u} (pair : U → U → U) (d x : U)
    {n : Nat} (v : Assignment U n) :
    encodeTuple pair d (extend x v) = pair x (encodeTuple pair d v) := rfl

theorem encodeTuple_injective {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (d : U) {n : Nat} (v w : Assignment U n)
    (h : encodeTuple pair d v = encodeTuple pair d w) : v = w := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨hh, ht⟩ := hinj h
    have htail := ih (tail v) (tail w) ht
    funext i
    exact Fin.cases hh (fun j => congrFun htail j) i

def TupleCodes {U : Type u} (pair : U → U → U) (d : U)
    (X : Pred U) (n : Nat) : Pred U :=
  fun t => ∃ v : Assignment U n, TupleIn X v ∧ t = encodeTuple pair d v

theorem tupleCodes_zero {U : Type u} (pair : U → U → U) (d : U) (X : Pred U) :
    TupleCodes pair d X 0 = one d := by
  funext t
  apply propext
  constructor
  · rintro ⟨v, _, h⟩
    exact h
  · intro h
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, h⟩

theorem tupleCodes_succ {U : Type u} (pair : U → U → U) (d : U)
    (X : Pred U) (n : Nat) :
    TupleCodes pair d X (n + 1) = sProduct pair X (TupleCodes pair d X n) := by
  funext t
  apply propext
  constructor
  · rintro ⟨v, hv, ht⟩
    exact ⟨v 0, encodeTuple pair d (tail v),
      ⟨hv 0, ⟨tail v, fun i => hv i.succ, rfl⟩⟩, ht⟩
  · rintro ⟨a, b, ⟨ha, ⟨v, hv, hb⟩⟩, ht⟩
    refine ⟨extend a v, tupleIn_extend_iff.mpr ⟨ha, hv⟩, ?_⟩
    simpa only [encode_extend, hb] using ht

theorem tupleCodes_mem {U : Type u} {pair : U → U → U} {d : U}
    {X : Pred U} {C : Pred U → Prop} (hC : Closed pair C)
    (hX : C X) (hd : C (one d)) (n : Nat) : C (TupleCodes pair d X n) := by
  induction n with
  | zero => simpa only [tupleCodes_zero] using hd
  | succ n ih =>
    rw [tupleCodes_succ]
    exact hC.product_mem hX ih

theorem encodeTuple_in_domain {U : Type u} {pair : U → U → U}
    {d : U} {X : Pred U} (hd : X d)
    (hpair : ∀ {a b}, X a → X b → X (pair a b))
    {n : Nat} (v : Assignment U n) (hv : TupleIn X v) :
    X (encodeTuple pair d v) := by
  induction n with
  | zero => exact hd
  | succ n ih => exact hpair (hv 0) (ih (tail v) (fun i => hv i.succ))

/-! ## Coordinate graphs and their binary constructions -/

def Coord {U : Type u} (pair : U → U → U) (d : U) (X : Pred U)
    {n : Nat} (i : Fin n) : Rel U :=
  fun t a => ∃ v : Assignment U n, TupleIn X v ∧
    t = encodeTuple pair d v ∧ a = v i

def firstStep {U : Type u} (pair : U → U → U) (d : U) (X : Pred U)
    (n : Nat) : Rel U :=
  inter (fstProj pair X) (fun t a => TupleCodes pair d X (n + 1) t ∧ X a)

def tailStep {U : Type u} (pair : U → U → U) (d : U) (X : Pred U)
    (n : Nat) : Rel U :=
  inter (sndProj pair X) (fun t a => TupleCodes pair d X (n + 1) t ∧ X a)

theorem coord_first {U : Type u} {pair : U → U → U} (hinj : PairInjective pair)
    {d : U} {X : Pred U} (hd : X d)
    (hpair : ∀ {a b}, X a → X b → X (pair a b)) (n : Nat) :
    Coord pair d X (0 : Fin (n + 1)) = firstStep pair d X n := by
  funext t a
  apply propext
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    exact ⟨⟨encodeTuple pair d (tail v), hv 0,
      encodeTuple_in_domain hd hpair (tail v) (fun i => hv i.succ), rfl⟩,
      ⟨⟨v, hv, rfl⟩, hv 0⟩⟩
  · rintro ⟨hp, ⟨v, hv, rfl⟩, _⟩
    have ha := ((fstProj_pair_iff hinj).mp hp).2.2
    exact ⟨v, hv, rfl, ha⟩

theorem coord_succ {U : Type u} {pair : U → U → U} (hinj : PairInjective pair)
    {d : U} {X : Pred U} (hd : X d)
    (hpair : ∀ {a b}, X a → X b → X (pair a b))
    {n : Nat} (i : Fin n) :
    Coord pair d X i.succ = comp (tailStep pair d X n) (Coord pair d X i) := by
  funext t a
  apply propext
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    have ht := encodeTuple_in_domain hd hpair (tail v) (fun i => hv i.succ)
    exact ⟨encodeTuple pair d (tail v),
      ⟨⟨v 0, hv 0, ht, rfl⟩, ⟨⟨v, hv, rfl⟩, ht⟩⟩,
      ⟨tail v, fun j => hv j.succ, rfl, rfl⟩⟩
  · rintro ⟨b, ⟨hq, ⟨v, hv, rfl⟩, _⟩, ⟨w, _, hb, ha⟩⟩
    have hb' : b = encodeTuple pair d (tail v) :=
      ((sndProj_pair_iff hinj).mp hq).2.2
    have hw : w = tail v := encodeTuple_injective hinj d w (tail v) (hb.symm.trans hb')
    subst w
    exact ⟨v, hv, rfl, ha⟩

theorem coord_mem {U : Type u} {pair : U → U → U} (hinj : PairInjective pair)
    {d : U} {X : Pred U} {C : Pred U → Prop} (hC : Closed pair C)
    (hX : C X) (hdset : C (one d)) (hd : X d)
    (hpair : ∀ {a b}, X a → X b → X (pair a b))
    (hp : C (encodeRel pair (fstProj pair X)))
    (hq : C (encodeRel pair (sndProj pair X)))
    {n : Nat} (i : Fin n) : C (encodeRel pair (Coord pair d X i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [coord_first hinj hd hpair]
      exact graph_inter_mem hinj hC hp
        (hC.product_mem (tupleCodes_mem hC hX hdset (n + 1)) hX)
    · rw [coord_succ hinj hd hpair]
      apply graph_comp_mem hinj hC
      · exact graph_inter_mem hinj hC hq
          (hC.product_mem (tupleCodes_mem hC hX hdset (n + 1)) hX)
      · exact ih j

/-! ## Atomic relations and the full lowering -/

def ambientMembership {U : Type u} (mem : U → U → Prop) (X : Pred U) : Rel U :=
  fun a b => X a ∧ X b ∧ mem a b

def equalTruth {U : Type u} (pair : U → U → U) (d : U) (X : Pred U)
    {n : Nat} (i j : Fin n) : Pred U :=
  domain (inter (Coord pair d X i) (Coord pair d X j))

def memberTruth {U : Type u} (mem : U → U → Prop) (pair : U → U → U)
    (d : U) (X : Pred U) {n : Nat} (i j : Fin n) : Pred U :=
  domain (inter (comp (Coord pair d X i) (ambientMembership mem X))
    (Coord pair d X j))

theorem equalTruth_iff {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (d : U) (X : Pred U)
    {n : Nat} (i j : Fin n) (t : U) :
    equalTruth pair d X i j t ↔ ∃ v : Assignment U n,
      t = encodeTuple pair d v ∧ TupleIn X v ∧ v i = v j := by
  constructor
  · rintro ⟨a, ⟨v, hv, ht, ha⟩, ⟨w, _, ht', ha'⟩⟩
    have hvw := encodeTuple_injective hinj d v w (ht.symm.trans ht')
    subst w
    exact ⟨v, ht, hv, ha.symm.trans ha'⟩
  · rintro ⟨v, ht, hv, heq⟩
    exact ⟨v i, ⟨v, hv, ht, rfl⟩, ⟨v, hv, ht, heq⟩⟩

theorem memberTruth_iff {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (mem : U → U → Prop) (d : U) (X : Pred U)
    {n : Nat} (i j : Fin n) (t : U) :
    memberTruth mem pair d X i j t ↔ ∃ v : Assignment U n,
      t = encodeTuple pair d v ∧ TupleIn X v ∧ mem (v i) (v j) := by
  constructor
  · rintro ⟨b, ⟨a, ⟨v, hv, ht, ha⟩, _, _, hab⟩, ⟨w, _, ht', hb⟩⟩
    have hvw := encodeTuple_injective hinj d v w (ht.symm.trans ht')
    subst w
    refine ⟨v, ht, hv, ?_⟩
    simpa only [ha, hb] using hab
  · rintro ⟨v, ht, hv, hmem⟩
    exact ⟨v j, ⟨v i, ⟨v, hv, ht, rfl⟩, hv i, hv j, hmem⟩,
      ⟨v, hv, ht, rfl⟩⟩

/-- Every branch is one of the original binary relational constructions.
Empty truth is obtained by relative difference of the tuple domain with itself. -/
def lower {U : Type u} (mem : U → U → Prop) (pair : U → U → U)
    (d : U) (X : Pred U) : {n : Nat} → RelExpr n → Pred U
  | n, .empty => sDiff (TupleCodes pair d X n) (TupleCodes pair d X n)
  | _, .atomic .equality c => equalTruth pair d X (c 0) (c 1)
  | _, .atomic .membership c => memberTruth mem pair d X (c 0) (c 1)
  | _, .inter r s => sInter (lower mem pair d X r) (lower mem pair d X s)
  | n, .complement r => sDiff (TupleCodes pair d X n) (lower mem pair d X r)
  | _, .projectFirst r => sRange pair (lower mem pair d X r)

/-- Exact semantics on all objects, including exclusion of non-tuple codes. -/
theorem lower_correct {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (mem : U → U → Prop) (d : U) (X : Pred U)
    {n : Nat} (r : RelExpr n) (t : U) :
    lower mem pair d X r t ↔ ∃ v : Assignment U n,
      t = encodeTuple pair d v ∧ r.eval mem X v := by
  induction r generalizing t with
  | empty =>
    constructor
    · rintro ⟨h, hn⟩
      exact False.elim (hn h)
    · rintro ⟨_, _, h⟩
      exact False.elim h
  | atomic b c =>
    cases b with
    | equality => exact equalTruth_iff hinj d X (c 0) (c 1) t
    | membership => exact memberTruth_iff hinj mem d X (c 0) (c 1) t
  | inter r s ihr ihs =>
    constructor
    · rintro ⟨hr, hs⟩
      obtain ⟨v, ht, hv⟩ := (ihr t).mp hr
      obtain ⟨w, ht', hw⟩ := (ihs t).mp hs
      have hvw := encodeTuple_injective hinj d v w (ht.symm.trans ht')
      subst w
      exact ⟨v, ht, hv, hw⟩
    · rintro ⟨v, ht, hr, hs⟩
      exact ⟨(ihr t).mpr ⟨v, ht, hr⟩, (ihs t).mpr ⟨v, ht, hs⟩⟩
  | complement r ihr =>
    constructor
    · rintro ⟨⟨v, hv, ht⟩, hn⟩
      exact ⟨v, ht, hv, fun hr => hn ((ihr t).mpr ⟨v, ht, hr⟩)⟩
    · rintro ⟨v, ht, hv, hn⟩
      refine ⟨⟨v, hv, ht⟩, ?_⟩
      intro hr
      obtain ⟨w, ht', hw⟩ := (ihr t).mp hr
      have hvw := encodeTuple_injective hinj d v w (ht.symm.trans ht')
      subst w
      exact hn hw
  | projectFirst r ihr =>
    constructor
    · intro hr
      obtain ⟨a, ha⟩ := (range_iff hinj _ t).mp hr
      obtain ⟨v, ht, hv⟩ := (ihr (pair a t)).mp ha
      obtain ⟨_, htail⟩ := hinj ht
      refine ⟨tail v, htail, v 0, ?_⟩
      simpa only [extend_head_tail] using hv
    · rintro ⟨v, ht, a, ha⟩
      apply (range_iff hinj _ t).mpr
      refine ⟨a, (ihr (pair a t)).mpr ⟨extend a v, ?_, ha⟩⟩
      rw [encode_extend, ht]

theorem lower_correct_at_code {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (mem : U → U → Prop) (d : U) (X : Pred U)
    {n : Nat} (r : RelExpr n) (v : Assignment U n) :
    lower mem pair d X r (encodeTuple pair d v) ↔ r.eval mem X v := by
  rw [lower_correct hinj]
  constructor
  · rintro ⟨w, heq, hw⟩
    have h := encodeTuple_injective hinj d v w heq
    subst w
    exact hw
  · intro h
    exact ⟨v, rfl, h⟩

theorem formula_lower_correct {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (mem : U → U → Prop) (d : U) (X : Pred U)
    {n : Nat} (p : Formula n) (v : Assignment U n) :
    lower mem pair d X (compile p) (encodeTuple pair d v) ↔
      TupleIn X v ∧ p.holds mem X v := by
  rw [lower_correct_at_code hinj, compile_correct]

/-- All finite-arity expressions lower into any family with exactly these
binary operation closures and the stated seed relations. -/
theorem lower_mem {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (mem : U → U → Prop)
    {d : U} {X : Pred U} {C : Pred U → Prop} (hC : Closed pair C)
    (hX : C X) (hdset : C (one d)) (hd : X d)
    (hpair : ∀ {a b}, X a → X b → X (pair a b))
    (hp : C (encodeRel pair (fstProj pair X)))
    (hq : C (encodeRel pair (sndProj pair X)))
    (hE : C (encodeRel pair (ambientMembership mem X)))
    {n : Nat} (r : RelExpr n) : C (lower mem pair d X r) := by
  have hc {k : Nat} (i : Fin k) : C (encodeRel pair (Coord pair d X i)) :=
    coord_mem hinj hC hX hdset hd hpair hp hq i
  induction r with
  | empty =>
    exact hC.diff_mem (tupleCodes_mem hC hX hdset _) (tupleCodes_mem hC hX hdset _)
  | atomic b c =>
    cases b with
    | equality =>
      exact graph_domain_mem hinj hC (graph_inter_mem hinj hC (hc (c 0)) (hc (c 1)))
    | membership =>
      exact graph_domain_mem hinj hC
        (graph_inter_mem hinj hC (graph_comp_mem hinj hC (hc (c 0)) hE) (hc (c 1)))
  | inter r s ihr ihs => exact hC.inter_mem ihr ihs
  | complement r ihr => exact hC.diff_mem (tupleCodes_mem hC hX hdset _) ihr
  | projectFirst r ihr => exact hC.domain_mem (hC.converse_mem ihr)

/-! ## Parameter sections require only their designated singleton seeds -/

theorem product_ones {U : Type u} (pair : U → U → U) (a b : U) :
    sProduct pair (one a) (one b) = one (pair a b) := by
  funext z
  apply propext
  constructor
  · rintro ⟨x, y, ⟨rfl, rfl⟩, hz⟩
    exact hz
  · intro hz
    exact ⟨a, b, ⟨rfl, rfl⟩, hz⟩

theorem one_encodeTuple_mem {U : Type u} {pair : U → U → U} {d : U}
    {C : Pred U → Prop} (hC : Closed pair C) (hdset : C (one d))
    {n : Nat} (v : Assignment U n) (hv : ∀ i, C (one (v i))) :
    C (one (encodeTuple pair d v)) := by
  induction n with
  | zero => exact hdset
  | succ n ih =>
    have h := hC.product_mem (hv 0) (ih (tail v) (fun i => hv i.succ))
    simpa only [product_ones] using! h

def binarySection {U : Type u} (pair : U → U → U) (d : U)
    (X A : Pred U) {n : Nat} (params : Assignment U n) : Pred U :=
  sDomain pair (sInter A (sProduct pair X (one (encodeTuple pair d params))))

theorem binarySection_correct {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (mem : U → U → Prop) (d : U) (X : Pred U)
    {n : Nat} (r : RelExpr (n + 1)) (params : Assignment U n) :
    binarySection pair d X (lower mem pair d X r) params =
      parameterSection mem X r params := by
  funext x
  apply propext
  constructor
  · rintro ⟨b, hr, hb⟩
    obtain ⟨_, hb'⟩ := (encode_at_pair hinj _ x b).mp hb
    change b = encodeTuple pair d params at hb'
    have hr' : lower mem pair d X r (encodeTuple pair d (extend x params)) := by
      simpa only [encode_extend, hb'] using hr
    exact (lower_correct_at_code hinj mem d X r (extend x params)).mp hr'
  · intro h
    have hx : X x := ((tupleIn_extend_iff).mp (r.eval_supported (extend x params) h)).1
    refine ⟨encodeTuple pair d params, ?_, ?_⟩
    · exact (lower_correct_at_code hinj mem d X r (extend x params)).mpr h
    · exact (encode_at_pair hinj _ x (encodeTuple pair d params)).mpr ⟨hx, rfl⟩

theorem binarySection_mem {U : Type u} {pair : U → U → U} {d : U}
    {X A : Pred U} {C : Pred U → Prop} (hC : Closed pair C)
    (hX : C X) (hA : C A) (hdset : C (one d))
    {n : Nat} (params : Assignment U n) (hp : ∀ i, C (one (params i))) :
    C (binarySection pair d X A params) := by
  exact hC.domain_mem
    (hC.inter_mem hA (hC.product_mem hX (one_encodeTuple_mem hC hdset params hp)))

/-- A unique formula definition, with only designated parameter singletons,
produces its literal singleton by the original binary operations. -/
theorem binary_unique_singleton_mem {U : Type u} {pair : U → U → U}
    (hinj : PairInjective pair) (mem : U → U → Prop)
    {d : U} {X : Pred U} {C : Pred U → Prop} (hC : Closed pair C)
    (hX : C X) (hdset : C (one d)) (hd : X d)
    (hpair : ∀ {a b}, X a → X b → X (pair a b))
    (hp : C (encodeRel pair (fstProj pair X)))
    (hq : C (encodeRel pair (sndProj pair X)))
    (hE : C (encodeRel pair (ambientMembership mem X)))
    {n : Nat} (p : Formula (n + 1)) (params : Assignment U n)
    (hparams : TupleIn X params) (hseeds : ∀ i, C (one (params i)))
    (a : U) (ha : X a) (hdef : p.holds mem X (extend a params))
    (hunique : ∀ x, X x → p.holds mem X (extend x params) → x = a) :
    C (one a) := by
  have h := binarySection_mem hC hX
    (lower_mem hinj mem hC hX hdset hd hpair hp hq hE (compile p)) hdset params hseeds
  rw [binarySection_correct hinj,
    compiled_unique_definition mem X p params hparams a ha hdef hunique] at h
  exact h

end OperationalUniverses.BinaryLowering
