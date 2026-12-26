import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Basic

/-!
# Normalizing the palette

The finite tests enumerate restricted growth strings. The first symbol
is 0. Each further symbol can be an old colour or the first unused one.
Every assignment has a permutation of the palette in this list.
-/

namespace Bounds811.Five
abbrev C (m : ℕ) := Fin m
variable {m : ℕ}

def bump (k : ℕ) (x : C m) := max k (x.val + 1)

def GrowsAt : ℕ → List (C m) → Prop
  | _, [] => True
  | k, x::xs => x.val ≤ k ∧ GrowsAt (bump k x) xs

private theorem bring (k : ℕ) (x : C m) :
    ∃ σ : Equiv.Perm (C m), (σ x).val ≤ k ∧ ∀ y : C m, y.val < k → σ y = y := by
  by_cases h : k < x.val
  · let z : C m := ⟨k,h.trans x.isLt⟩
    refine ⟨Equiv.swap x z,by simp [z],fun y hy => ?_⟩
    exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (hy.trans h).ne)
      (Fin.ne_of_val_ne hy.ne)
  · exact ⟨Equiv.refl _,le_of_not_gt h,fun _ _ => rfl⟩

private theorem arrange_aux (xs : List (C m)) (u : Equiv.Perm (C m)) (k : ℕ) :
    ∃ σ : Equiv.Perm (C m), GrowsAt k (xs.map (u.trans σ)) ∧ ∀ y : C m, y.val < k → σ y = y := by
  induction xs generalizing u k with
  | nil => exact ⟨Equiv.refl _,trivial,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨σ,b,c⟩ := bring k (u x)
    obtain ⟨τ,h,st⟩ := ih (u.trans σ) (bump k (σ (u x)))
    -- Apply the first transposition to the tail as well.
    have hold : τ (σ (u x)) = σ (u x) := st _ (by unfold bump; omega)
    refine ⟨σ.trans τ,?_,fun y hy => ?_⟩
    · simp only [List.map_cons,Equiv.trans_apply,hold,GrowsAt]
      exact ⟨b,h⟩
    · rw [Equiv.trans_apply,c _ hy]
      exact st _ (by unfold bump; omega)

theorem arrange (xs : List (C m)) (k : ℕ) :
    ∃ σ : Equiv.Perm (C m), GrowsAt k (xs.map σ) := by
  obtain ⟨σ,h,_⟩ := arrange_aux xs (Equiv.refl _) k
  exact ⟨σ,h⟩

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem every_ok {n : ℕ} {f : ℕ → Bool} (h : every f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact ih h.1 lt
    · exact h.2

def scan (k : ℕ) (f : C m → Bool) : Bool :=
  every (fun i => if h : i < m then f ⟨i,h⟩ else true) (k+1)

theorem scan_ok {k : ℕ} {f : C m → Bool} {x : C m} (h : scan k f = true)
    (hx : x.val ≤ k) : f x = true := by
  unfold scan at h
  have a := every_ok h (Nat.lt_succ_of_le hx)
  rw [dif_pos x.isLt] at a
  exact a

end Bounds811.Five
