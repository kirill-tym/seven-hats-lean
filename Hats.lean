import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Hats

open Fintype
open scoped Classical

abbrev Board (I : Type) := I → Bool
abbrev Strategy (I : Type) := Board I → I → Option Bool

variable {I : Type} [DecidableEq I]

def toggle (i : I) (x : Board I) : Board I :=
  fun j => if j = i then !x j else x j

@[simp] theorem toggle_here (i : I) (x : Board I) : toggle i x i = !x i := by
  simp [toggle]

@[simp] theorem toggle_twice (i : I) (x : Board I) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

def Legal (s : Strategy I) : Prop :=
  ∀ x i, s (toggle i x) i = s x i

def Win (s : Strategy I) (x : Board I) : Prop :=
  (∃ i, s x i = some (x i)) ∧ (∀ i b, s x i = some b → b = x i)

def Covers (D : Board I → Prop) : Prop :=
  ∀ x, ¬D x → ∃ i, D (toggle i x)

theorem losses_cover {s : Strategy I} (h : Legal s) :
    Covers (fun x => ¬Win s x) := by
  intro x hx
  have hw : Win s x := not_not.mp hx
  obtain ⟨i, hi⟩ := hw.1
  refine ⟨i, fun ht => ?_⟩
  have e := ht.2 i (x i) ((h x i).trans hi)
  rw [toggle_here] at e
  exact Bool.not_ne_self _ e.symm

noncomputable def avoid (D : Board I → Prop) : Strategy I :=
  fun x i =>
    if D x then
      if D (toggle i x) then none else some (!x i)
    else
      if D (toggle i x) then some (x i) else none

theorem avoid_legal (D : Board I → Prop) : Legal (avoid D) := by
  intro x i
  by_cases hx : D x <;> by_cases ht : D (toggle i x) <;> simp [avoid, hx, ht]

theorem avoid_wins {D : Board I → Prop} (h : Covers D) (x : Board I) :
    Win (avoid D) x ↔ ¬D x := by
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩ hx
    by_cases ht : D (toggle i x) <;> simp [avoid, hx, ht] at hi
  · intro hx
    obtain ⟨i, hi⟩ := h x hx
    refine ⟨⟨i, by simp [avoid, hx, hi]⟩, ?_⟩
    intro j b hb
    by_cases ht : D (toggle j x) <;> simp [avoid, hx, ht] at hb
    exact hb.symm

theorem cover_iff (D : Board I → Prop) :
    Covers D ↔ ∃ s : Strategy I, Legal s ∧ ∀ x, (¬Win s x ↔ D x) := by
  constructor
  · intro h
    exact ⟨avoid D, avoid_legal D, fun x => by rw [avoid_wins h, not_not]⟩
  · rintro ⟨s, hs, he⟩ x hx
    obtain ⟨i, hi⟩ := losses_cover hs x (fun hn => hx ((he x).mp hn))
    exact ⟨i, (he _).mp hi⟩

def step : Option I → Board I → Board I
  | none => id
  | some i => toggle i

@[simp] theorem step_twice (j : Option I) (x : Board I) : step j (step j x) = x := by
  cases j <;> simp [step]

theorem step_comm (j k : Option I) (x : Board I) :
    step j (step k x) = step k (step j x) := by
  cases j with
  | none => rfl
  | some i =>
    cases k with
    | none => rfl
    | some l =>
      funext r
      simp only [step, toggle]
      split_ifs <;> rfl

variable [Fintype I]

noncomputable def wins (s : Strategy I) : ℕ := card {x // Win s x}
noncomputable def losses (s : Strategy I) : ℕ := card {x // ¬Win s x}

theorem total (s : Strategy I) : wins s + losses s = 2 ^ card I := by
  have h := card_congr (Equiv.sumCompl (Win s))
  rw [card_sum, card_fun, card_bool] at h
  exact h

theorem upper_bound {s : Strategy I} (hs : Legal s) :
    wins s ≤ losses s * card I := by
  let W := {x // Win s x}
  let L := {x // ¬Win s x}
  have near (x : W) : ∃ i, ¬Win s (toggle i x.val) :=
    losses_cover hs x.val (not_not.mpr x.property)
  let index (x : W) := (near x).choose
  let encode (x : W) : L × I :=
    (⟨toggle (index x) x.val, (near x).choose_spec⟩, index x)
  let decode (p : L × I) : Board I := toggle p.2 p.1.val
  have back (x : W) : decode (encode x) = x.val := toggle_twice _ _
  have hinj : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    exact (back x).symm.trans ((congrArg decode hxy).trans (back y))
  have h := card_le_of_injective encode hinj
  rw [card_prod] at h
  exact h

abbrev Bits (m : ℕ) := Fin m → ZMod 2

variable {m : ℕ}

theorem twice (v : Bits m) : v + v = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (v j)

def checksum (a : I → Bits m) (x : Board I) : Bits m :=
  ∑ i, if x i then a i else 0

theorem checksum_toggle (a : I → Bits m) (i : I) (x : Board I) :
    checksum a (toggle i x) = checksum a x + a i := by
  have h : (∑ j, if j = i then a j else 0) = a i := Fintype.sum_ite_eq' i a
  unfold checksum
  rw [← h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    cases hx : x i <;> simp [hx, twice]
  · simp [toggle, hj]

def Full (a : I → Bits m) : Prop :=
  ∀ v, v ≠ 0 → ∃ i, a i = v

noncomputable def play (a : I → Bits m) : Strategy I :=
  avoid (fun x => checksum a x = 0)

theorem play_legal (a : I → Bits m) : Legal (play a) :=
  avoid_legal _

theorem play_wins {a : I → Bits m} (ha : Full a) (x : Board I) :
    Win (play a) x ↔ checksum a x ≠ 0 := by
  apply avoid_wins
  intro y hy
  obtain ⟨i, hi⟩ := ha (checksum a y) hy
  exact ⟨i, by simp only [checksum_toggle, hi, twice]⟩

theorem exact_count {a : I → Bits m} (ha : Full a) :
    losses (play a) * 2 ^ m = 2 ^ card I := by
  let L := {x // ¬Win (play a) x}
  have lost (x : Board I) : ¬Win (play a) x ↔ checksum a x = 0 := by
    rw [play_wins ha, not_ne_iff]
  let shift (v : Bits m) (x : Board I) :=
    if h : v = 0 then x else toggle (ha v h).choose x
  have shift_sum (v : Bits m) (x : Board I) :
      checksum a (shift v x) = checksum a x + v := by
    by_cases hv : v = 0
    · simp [shift, hv]
    · simp [shift, hv, checksum_toggle, (ha v hv).choose_spec]
  have cancel (v : Bits m) (x : Board I) : shift v (shift v x) = x := by
    by_cases hv : v = 0 <;> simp [shift, hv]
  let split (x : Board I) : L × Bits m :=
    (⟨shift (checksum a x) x, (lost _).mpr (by rw [shift_sum, twice])⟩, checksum a x)
  let join (p : L × Bits m) : Board I := shift p.2 p.1.val
  have right : Function.RightInverse join split := by
    rintro ⟨y, v⟩
    have hv : checksum a (shift v y.val) = v := by
      rw [shift_sum, (lost _).mp y.property, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change shift (checksum a (shift v y.val)) (shift v y.val) = y.val
      rw [hv, cancel]
    · exact hv
  have e : Board I ≃ L × Bits m := ⟨split, join, fun _ => cancel _ _, right⟩
  have h := (card_congr e).symm
  have hb : card (Bits m) = 2 ^ m := by simp [Bits, ZMod.card]
  rw [card_prod, hb, card_fun, card_bool] at h
  exact h

abbrev Seven := {v : Bits 3 // v ≠ 0}
abbrev Eight := Bits 3

theorem seven_size : card Seven = 7 := by
  rw [card_subtype_compl (fun v : Bits 3 => v = 0)]
  simp [Bits, ZMod.card]

theorem eight_size : card Eight = 8 := by
  simp [Eight, Bits, ZMod.card]

theorem seven_optimal :
    (∃ s : Strategy Seven, Legal s ∧ wins s = 112) ∧
    (∀ s : Strategy Seven, Legal s → wins s ≤ 112) := by
  constructor
  · let a : Seven → Bits 3 := fun i => i.val
    have ha : Full a := fun v hv => ⟨⟨v, hv⟩, rfl⟩
    refine ⟨play a, play_legal a, ?_⟩
    have h := exact_count ha
    have t := total (play a)
    rw [seven_size] at h t
    omega
  · intro s hs
    have h := upper_bound hs
    have t := total s
    rw [seven_size] at h t
    omega

def around (f : Board I → ℕ) (x : Board I) : ℕ :=
  ∑ j : Option I, f (step j x)

theorem around_swap (f g : Board I → ℕ) :
    (∑ x, f x * around g x) = ∑ x, g x * around f x := by
  simp only [around, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x j => g x * f (step j x))]
  apply Finset.sum_congr rfl
  intro j _
  apply Fintype.sum_equiv (Function.Involutive.toPerm (step j) (step_twice j))
  intro x
  change f x * g (step j x) = g (step j x) * f (step j (step j x))
  rw [step_twice, Nat.mul_comm]

theorem around_total (f : Board I → ℕ) :
    (∑ x, around f x) = (card I + 1) * ∑ x, f x := by
  have h := around_swap (fun _ => 1) f
  simp only [one_mul] at h
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [around, Nat.mul_comm]

theorem parity (f : Board I → ℕ) (x : Board I) (hx : f x = 0) :
    2 ∣ around (around f) x := by
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  let t (p : Option I × Option I) : ZMod 2 := f (step p.2 (step p.1 x))
  have ht : ∑ p, t p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
    · rintro ⟨j, k⟩ _
      change (f (step k (step j x)) : ZMod 2) + (f (step j (step k x)) : ZMod 2) = 0
      rw [step_comm j k]
      exact (by decide : ∀ z : ZMod 2, z + z = 0) _
    · rintro ⟨j, k⟩ _ hn he
      have h : k = j := congrArg Prod.fst he
      subst k
      simp [t, hx] at hn
  rw [Fintype.sum_prod_type] at ht
  simpa only [around, Nat.cast_sum, t] using ht

noncomputable def mark (D : Board I → Prop) (x : Board I) : ℕ :=
  if D x then 1 else 0

theorem covered {D : Board I → Prop} (h : Covers D) (x : Board I) :
    1 ≤ around (mark D) x := by
  have aux (j : Option I) (hj : D (step j x)) : 1 ≤ around (mark D) x := by
    have h1 : mark D (step j x) = 1 := if_pos hj
    rw [← h1]
    exact Finset.single_le_sum (f := fun k => mark D (step k x))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  by_cases hx : D x
  · exact aux none hx
  · obtain ⟨i, hi⟩ := h x hx
    exact aux (some i) hi

theorem around_add (f g : Board I → ℕ) (x : Board I) :
    around f x + around g x = ∑ j : Option I, (f (step j x) + g (step j x)) := by
  simp only [around, Finset.sum_add_distrib]

theorem sum_mark (D : Board I → Prop) :
    (∑ x, mark D x) = card {x // D x} := by
  rw [card_subtype, Finset.card_filter]
  rfl

theorem even_bound {s : Strategy I} (hs : Legal s)
    (he : 2 ∣ card I) (hp : 0 < card I) :
    2 ^ card I ≤ card I * losses s := by
  let d := mark (fun x => ¬Win s x)
  let w := mark (Win s)
  let e (x : Board I) := around d x - 1
  have wd (x : Board I) : w x + d x = 1 := by
    by_cases h : Win s x <;> simp [d, w, mark, h]
  have ed (x : Board I) : e x + 1 = around d x :=
    Nat.sub_add_cancel (covered (losses_cover hs) x)
  have balance (x : Board I) : around w x + around d x = card I + 1 := by
    rw [around_add]
    simp only [wd, Finset.sum_const, Finset.card_univ, card_option, smul_eq_mul, mul_one]
  have local_lower (x : Board I) : w x ≤ w x * around e x := by
    by_cases hx : w x = 0
    · simp [hx]
    have hdx : d x = 0 := by have := wd x; omega
    have hpar := parity d x hdx
    have hsums : around e x + (card I + 1) = around (around d) x := by
      have h1 : around (fun _ : Board I => 1) x = card I + 1 := by simp [around]
      rw [← h1, around_add]
      simp only [ed, around]
    have hpos : 1 ≤ around e x := by omega
    exact Nat.le_mul_of_pos_right _ hpos
  have local_upper (x : Board I) : e x * around w x ≤ e x * (card I - 1) := by
    by_cases hx : e x = 0
    · simp [hx]
    apply Nat.mul_le_mul_left
    have := balance x
    have := ed x
    omega
  have bound : wins s ≤ (∑ x, e x) * (card I - 1) := by
    calc
      wins s = ∑ x, w x := (sum_mark _).symm
      _ ≤ ∑ x, w x * around e x := Finset.sum_le_sum (fun x _ => local_lower x)
      _ = ∑ x, e x * around w x := around_swap w e
      _ ≤ ∑ x, e x * (card I - 1) := Finset.sum_le_sum (fun x _ => local_upper x)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have count : (∑ x, e x) + 2 ^ card I = (card I + 1) * losses s := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => ed x)
    rw [Finset.sum_add_distrib, around_total, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, card_fun, card_bool] at h
    have hd : (∑ x, d x) = losses s := by
      unfold losses
      rw [card_subtype, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : Win s x <;> simp [d, mark, h]
    rw [hd] at h
    exact h
  rw [Nat.add_mul, one_mul] at count
  have t := total s
  have key : card I * losses s ≤ card I * ∑ x, e x := by
    rw [Nat.mul_sub, Nat.mul_one] at bound
    rw [Nat.mul_comm (card I) (∑ x, e x)]
    have hmul := Nat.mul_le_mul_left (∑ x, e x) hp
    rw [Nat.mul_one] at hmul
    omega
  have hle := Nat.le_of_mul_le_mul_left key hp
  omega

def duplicate (i : Eight) : Bits 3 :=
  if i = 0 then fun _ => 1 else i

theorem duplicate_full : Full duplicate := by
  intro v hv
  exact ⟨v, by simp [duplicate, hv]⟩

theorem everyone_speaks (i : Eight) :
    ∃ x, Win (play duplicate) x ∧ play duplicate x i = some (x i) := by
  let z : Board Eight := fun _ => false
  have hz : checksum duplicate z = 0 := by simp [checksum, z]
  have hn : duplicate i ≠ 0 := by
    by_cases hi : i = 0
    · intro h
      have h0 := congrFun h 0
      simp [duplicate, hi] at h0
    · simp [duplicate, hi]
  have hx : checksum duplicate (toggle i z) ≠ 0 := by
    rw [checksum_toggle, hz, zero_add]
    exact hn
  exact ⟨toggle i z, (play_wins duplicate_full _).mpr hx,
    by simp [play, avoid, hx, hz]⟩

theorem eight_optimal :
    (∃ s : Strategy Eight, Legal s ∧ wins s = 224) ∧
    (∀ s : Strategy Eight, Legal s → wins s ≤ 224) := by
  constructor
  · refine ⟨play duplicate, play_legal _, ?_⟩
    have h := exact_count duplicate_full
    have t := total (play duplicate)
    rw [eight_size] at h t
    omega
  · intro s hs
    have h := even_bound hs (by rw [eight_size]; decide) (by rw [eight_size]; decide)
    have t := total s
    rw [eight_size] at h t
    omega

end Hats
