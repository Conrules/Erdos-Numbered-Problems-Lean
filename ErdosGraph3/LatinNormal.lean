import ErdosGraph3.LatinWord
import Mathlib.Logic.Equiv.Basic

/-!
# Ordering the cycles without enumerating all permutations

Relabel the image of each position i, if needed, by swapping it
with i+1. No previous position or image is disturbed.
-/

namespace Bounds811.Latin

def rename (u p : Perm) : Perm := u.symm.trans (p.trans u)

theorem rename_apply (u p : Perm) (i : I) : rename u p i = u (p (u.symm i)) := rfl

theorem rename_twice (u v p : Perm) :
    rename v (rename u p) = rename (u.trans v) p := rfl

private theorem bound_aux (p : Perm) (k : ℕ) (hk : k ≤ 8) :
    ∃ u : Perm, ∀ i : I, i.val < k → (rename u p i).val ≤ i.val+1 := by
  induction k with
  | zero => exact ⟨Equiv.refl _,by simp⟩
  | succ k ih =>
    obtain ⟨u,h⟩ := ih (by omega)
    let i : I := ⟨k,hk⟩
    let q := rename u p
    by_cases small : (q i).val ≤ k+1
    · refine ⟨u,fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
      · exact h _ lt
      · have : j = i := Fin.ext eq
        subst j
        exact small
    let t : I := ⟨k+1,by have := (q i).isLt; omega⟩
    let v := Equiv.swap (q i) t
    have fixed (x : I) (hx : x.val ≤ k) : v x = x := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact Fin.ne_of_val_ne (by omega)
      · exact Fin.ne_of_val_ne (show x.val ≠ k+1 by omega)
    refine ⟨u.trans v,fun j hj => ?_⟩
    rw [← rename_twice]
    change (v (q (v.symm j))).val ≤ j.val+1
    have fix : v.symm j = j := v.symm_apply_eq.mpr (fixed j (by omega)).symm
    rw [fix]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
    · have e : (q j).val ≤ j.val+1 := h _ lt
      rw [fixed (q j) (by omega)]
      exact e
    have : j = i := Fin.ext eq
    subst j
    change ((Equiv.swap (q i) t) (q i)).val ≤ k+1
    rw [Equiv.swap_apply_left]

theorem normal (p : Perm) :
    ∃ u : Perm, ∀ i : I, (rename u p i).val ≤ i.val+1 := by
  obtain ⟨u,h⟩ := bound_aux p 8 le_rfl
  exact ⟨u,fun i => h i i.isLt⟩

#print axioms normal
end Bounds811.Latin
