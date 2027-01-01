import ErdosGraph3.TriangleWindowsCover

/-!
# Many simultaneous witnesses in short intervals

In [m,m+l] with m ≤ r l and l ≥ 4d, more than l/(4d)
indices clear the lower benchmark for length d while
their normalized gap stays at most 4(r+1)d.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

def cap (r d : ℕ) : ℝ := 4*(r+1:ℝ)*d

theorem abundance (q : 2 ≤ m) (p : 1 ≤ d) (i : m ≤ r*l) (j : 4*d ≤ l) :
    l < 4 * #(good m (m+l) d (cap r d)) * d := by
  have b : 0 < cap r d := by unfold cap;positivity
  have t := simultaneous q (by omega : 2 ≤ m+l) p b
  rw [cap] at t
  push_cast at t
  let N := #(good m (m+l) d (cap r d))
  change l < 4*N*d
  have e : (m:ℝ) ≤ r*(l:ℝ) := by exact_mod_cast i
  have z : 4*(d:ℝ) ≤ l := by exact_mod_cast j
  have a : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have w : (l:ℝ) < 4*(N:ℝ)*d := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((r:ℝ)+1)*d by positivity)
    unfold N cap
    linarith only [t,mul_le_mul_of_nonneg_right e a.le,
      mul_le_mul_of_nonneg_right z (show 0 ≤ ((r:ℝ)+1)*d by positivity),
      a,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) a.le]
  exact_mod_cast w

theorem exists_good (q : 2 ≤ m) (p : 1 ≤ d) (i : m ≤ r*l) (j : 4*d ≤ l) :
    ∃ k, m ≤ k ∧ k ≤ m+l ∧ benchmark d ≤ gap k ∧ cost k ≤ cap r d := by
  have z : 0 < #(good m (m+l) d (cap r d)) := by
    by_contra! e
    have t := abundance q p i j
    rw [Nat.eq_zero_of_le_zero e,mul_zero,zero_mul] at t
    omega
  obtain ⟨k,w⟩ := card_pos.mp z
  obtain ⟨a,b⟩ := mem_filter.mp w
  obtain ⟨h,g⟩ := mem_filter.mp a
  exact ⟨k,(mem_Icc.mp h).1,(mem_Icc.mp h).2,g,b⟩

#print axioms abundance
#print axioms exists_good
end Bounds544
