import Std

/-! Finite classical natural deduction. Finite contexts and de Bruijn variables.
An open axiom is a schema under all assignments. Terms are variables. -/
namespace ComparisonLogic
universe u v
inductive F (P : Type u) : Nat → Type u where
  | bot : F P n
  | eq : Fin n → Fin n → F P n
  | mem : Fin n → Fin n → F P n
  | pred : P → Fin n → F P n
  | imp : F P n → F P n → F P n
  | all : F P (n+1) → F P n

variable {P Q : Type u} {n m : Nat}
def liftVar (r : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (r i).succ)
def inst (i : Fin n) : Fin (n+1) → Fin n := Fin.cases i id

def ren {n m} (r : Fin n → Fin m) : F P n → F P m
  | .bot => .bot
  | .eq i j => .eq (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .pred k i => .pred k (r i)
  | .imp p q => .imp (ren r p) (ren r q)
  | .all p => .all (ren (liftVar r) p)

def tr (f : P → Q) {n} : F P n → F Q n
  | .bot => .bot
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .pred k i => .pred (f k) i
  | .imp p q => .imp (tr f p) (tr f q)
  | .all p => .all (tr f p)

theorem tr_ren (f : P → Q) (r : Fin n → Fin m) (p : F P n) :
    tr f (ren r p) = ren r (tr f p) := by
  induction p generalizing m <;> simp_all [tr, ren]

abbrev Theory (P : Type u) := ∀ {n}, F P n → Prop

inductive Der (T : Theory P) : {n : Nat} → List (F P n) → F P n → Prop where
  | base {n : Nat} {p : F P n} {Γ} : T p → Der T Γ p
  | hyp {n : Nat} {p : F P n} {Γ} : p ∈ Γ → Der T Γ p
  | intro {n : Nat} {p q : F P n} {Γ} : Der T (p :: Γ) q → Der T Γ (.imp p q)
  | mp {n : Nat} {p q : F P n} {Γ} : Der T Γ (.imp p q) → Der T Γ p → Der T Γ q
  | classical {n : Nat} {p : F P n} {Γ} : Der T (.imp p .bot :: Γ) .bot → Der T Γ p
  | refl {n : Nat} {i : Fin n} {Γ} : Der T Γ (.eq i i)
  | subst {n : Nat} {i j : Fin n} {p : F P (n+1)} {Γ} :
      Der T Γ (.eq i j) → Der T Γ (ren (inst i) p) → Der T Γ (ren (inst j) p)
  | gen {n : Nat} {p : F P (n+1)} {Γ : List (F P n)} :
      Der T (Γ.map (ren Fin.succ)) p → Der T Γ (.all p)
  | spec {n : Nat} {p : F P (n+1)} {Γ} (i : Fin n) :
      Der T Γ (.all p) → Der T Γ (ren (inst i) p)
  | rename {n m : Nat} {p : F P n} {Γ} (r : Fin n → Fin m) :
      Der T Γ p → Der T (Γ.map (ren r)) (ren r p)

def Consistent (T : Theory P) := ¬ Der T [] (.bot : F P 0)

theorem translate {T : Theory P} {U : Theory Q} (f : P → Q)
    (h : ∀ {n} {p : F P n} {Γ : List (F Q n)}, T p → Der U Γ (tr f p))
    {Γ : List (F P n)} {p} (d : Der T Γ p) :
    Der U (Γ.map (tr f)) (tr f p) := by
  induction d with
  | base hp => exact h hp
  | hyp hp => exact .hyp (List.mem_map_of_mem hp)
  | intro _ ih => exact .intro ih
  | mp _ _ ih ij => exact .mp ih ij
  | classical _ ih => exact .classical ih
  | refl => exact .refl
  | subst _ _ ih ij =>
    rw [tr_ren] at ij ⊢
    exact .subst ih ij
  | gen _ ih =>
    simp only [List.map_map, Function.comp_def, tr_ren] at ih
    apply Der.gen
    simpa only [List.map_map, Function.comp_def] using ih
  | spec i _ ih =>
    rw [tr_ren]
    exact .spec i ih
  | rename r _ ih =>
    simp only [List.map_map, Function.comp_def, tr_ren]
    simpa only [List.map_map, Function.comp_def] using Der.rename r ih

inductive Extension (T : Theory P) : Theory (Bool × P) where
  | old {n : Nat} {p : F P n} : T p → Extension T (tr (fun k => (false,k)) p)
  | forward {n : Nat} (k : P) (i : Fin n) :
      Extension T (.imp (.pred (false,k) i) (.pred (true,k) i))
  | backward {n : Nat} (k : P) (i : Fin n) :
      Extension T (.imp (.pred (true,k) i) (.pred (false,k) i))

theorem erase_embed (p : F P n) :
    tr Prod.snd (tr (fun k => (false,k)) p) = p := by
  induction p <;> simp_all [tr]

theorem conservative (T : Theory P) (p : F P n) :
    Der (Extension T) [] (tr (fun k => (false,k)) p) ↔ Der T [] p := by
  constructor
  · intro d
    have h : ∀ {m} {q : F (Bool × P) m} {Γ : List (F P m)},
        Extension T q → Der T Γ (tr Prod.snd q) := by
      intro m q Γ a
      cases a with
      | old hp => rw [erase_embed]; exact .base hp
      | forward | backward => exact .intro (.hyp List.mem_cons_self)
    simpa only [List.map_nil, erase_embed] using translate Prod.snd h d
  · intro d
    exact translate (U := Extension T) (fun k => (false,k)) (fun a => .base (.old a)) d

theorem equiconsistent (T : Theory P) : Consistent (Extension T) ↔ Consistent T :=
  not_congr (conservative T (.bot : F P 0))
end ComparisonLogic

namespace ComparisonLogic
universe u v
variable {P : Type u} {D : Type v} {n m : Nat}
variable (E : D → D → Prop) (A : P → D → Prop)

def val {n} (ρ : Fin n → D) : F P n → Prop
  | .bot => False
  | .eq i j => ρ i = ρ j
  | .mem i j => E (ρ i) (ρ j)
  | .pred k i => A k (ρ i)
  | .imp p q => val ρ p → val ρ q
  | .all p => ∀ x : D, val (Fin.cases x ρ) p

theorem val_ren (ρ : Fin m → D) (r : Fin n → Fin m) (p : F P n) :
    val E A ρ (ren r p) ↔ val E A (ρ ∘ r) p := by
  induction p generalizing m with
  | all p ih =>
    simp only [ren, val]
    apply forall_congr'
    intro x
    rw [ih]
    have h : (Fin.cases (motive := fun _ => D) x ρ) ∘ liftVar r =
        Fin.cases (motive := fun _ => D) x (ρ ∘ r) := by
      funext i
      cases i using Fin.cases <;> simp [liftVar]
    rw [h]
  | _ => simp_all [ren, val, Function.comp_def]

def Models (T : Theory P) := ∀ {n} {p : F P n}, T p → ∀ ρ, val E A ρ p

theorem sound {T : Theory P} (h : Models E A T)
    {Γ : List (F P n)} {p} (d : Der T Γ p) (ρ : Fin n → D)
    (g : ∀ q ∈ Γ, val E A ρ q) : val E A ρ p := by
  induction d with
  | base hp => exact h hp ρ
  | hyp hp => exact g _ hp
  | intro _ ih =>
    intro hp
    apply ih ρ
    simpa using And.intro hp g
  | mp _ _ ih ij => exact ih ρ g (ij ρ g)
  | classical _ ih =>
    apply Classical.byContradiction
    intro hn
    apply ih ρ
    simp only [List.forall_mem_cons]
    exact ⟨hn,g⟩
  | refl => rfl
  | @subst n i j p Γ _ _ ih ij =>
    have he : ρ i = ρ j := ih ρ g
    have e : ρ ∘ inst i = ρ ∘ inst j := by
      funext k
      cases k using Fin.cases <;> simp [inst, he]
    rw [val_ren, ← e, ← val_ren]
    exact ij ρ g
  | gen _ ih =>
    intro x
    apply ih
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    rw [val_ren]
    simpa [Function.comp_def] using g a ha
  | @spec n p Γ i _ ih =>
    rw [val_ren]
    have e : ρ ∘ inst i = Fin.cases (motive := fun _ => D) (ρ i) ρ := by
      funext k
      cases k using Fin.cases <;> simp [inst]
    rw [e]
    exact ih ρ g (ρ i)
  | rename r _ ih =>
    rw [val_ren]
    apply ih
    intro q hq
    exact (val_ren E A ρ r q).mp (g _ (List.mem_map_of_mem hq))

theorem consistent_of_model {T : Theory P} (h : Models E A T) : Consistent T := by
  intro d
  exact sound E A h d Fin.elim0 (by simp)

theorem val_embed (B : Bool × P → D → Prop)
    (hb : ∀ k, B (false,k) = A k) (p : F P n) (ρ : Fin n → D) :
    val E B ρ (tr (fun k => (false,k)) p) ↔ val E A ρ p := by
  induction p <;> simp_all [val, tr]

theorem extension_model {T : Theory P} (h : Models E A T)
    (B : Bool × P → D → Prop) (hb : ∀ k, B (false,k) = A k)
    (he : ∀ k, B (true,k) = A k) : Models E B (Extension T) := by
  intro n p a ρ
  cases a with
  | old hp => exact (val_embed E A B hb _ ρ).mpr (h hp ρ)
  | forward | backward => simp [val, hb, he]
end ComparisonLogic
