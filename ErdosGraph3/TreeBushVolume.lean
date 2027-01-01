import ErdosGraph3.TreeBushReach

/-!
# A binomial bound for the number of leaves

The first parameter bounds path length and the second bounds
the height of a complete binary subtree. Pascal's recurrence
accounts for the two possible sides of the top split.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

def volume (d h : ℕ) := ∑ j ∈ range (h+1), d.choose j

lemma first (d : ℕ) : volume d 0 = 1 := by simp [volume]

lemma empty_depth (h : ℕ) : volume 0 h = 1 := by
  rw [volume,sum_range_succ']
  simp [Nat.choose_zero_succ]

lemma volume_add (d h : ℕ) : volume (d+1) (h+1) = volume d (h+1) + volume d h := by
  unfold volume
  rw [sum_range_succ',sum_range_succ' (fun j => d.choose j) (h+1)]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,sum_add_distrib,Nat.succ_eq_add_one]
  omega

lemma volume_pos (d h : ℕ) : 1 ≤ volume d h := by
  rw [volume,sum_range_succ',Nat.choose_zero_right]
  omega

theorem volume_simple (d h : ℕ) : volume d h ≤ (d+1)^h := by
  induction d generalizing h with
  | zero => simp [empty_depth]
  | succ d ih =>
    cases h with
    | zero => simp [first]
    | succ h =>
      rw [volume_add,pow_succ]
      have i := ih (h+1)
      rw [pow_succ] at i
      calc
        _ ≤ (d+1)^h*(d+1) + (d+1)^h := Nat.add_le_add i (ih h)
        _ = (d+1)^h*(d+1+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

#print axioms volume_add
#print axioms volume_simple
end Bounds564
