import ErdosGraph3.BipartiteEnvelope

/-!
# Parameter checks for t = 4k−7, 4k−6 and (when k is even) 4k−5

Here m = k−1. At t=4m−2 in the zero-corner case the
projection must have rank at least 2m+2. Up to rank 2m+3
we use the Frobenius bound. Starting at 2m+4 the uniform
slope is sufficient. Each expansion is in m−24.
-/

namespace Bounds558.Trace

theorem feasible.rank_ge {s t r m : ℚ} {n p : ℕ}
    (f : feasible s t r m n) (pos : 0 < s)
    (h : s*(p:ℚ)^2 < (s+r)^2) : p+1 ≤ n := by
  by_contra! z
  have e : (n:ℚ) ≤ p := by exact_mod_cast (show n ≤ p by omega)
  exact h.not_ge (f.1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg n) e 2) pos.le))

set_option maxHeartbeats 1550000 in
theorem fringe_tight {m n : ℕ} (hm : 24 ≤ m)
    (f : feasible ((4*(m:ℚ)-2)*m+1) (4*m-2) (4*m-2) m n) : False := by
  let u : ℚ := m-24
  have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hm)
  have eq : (m:ℚ) = u+24 := by unfold u; ring
  have g := f.rank_ge (p := 2*m+1) (by rw [eq]; ring_nf; positivity)
    (by push_cast; rw [eq]; apply sub_pos.mp; ring_nf; positivity)
  by_cases w : n ≤ 2*m+3
  · have h₁ : 2*(m:ℚ)+2 ≤ n := by exact_mod_cast g
    have h₂ : (n:ℚ) ≤ 2*m+3 := by exact_mod_cast w
    apply f.contradict (a := 2*m-1/2) (q := 2*m-2) (v := 2*m) h₁
    · rw [eq]; ring_nf; positivity
    · right
      constructor
      · rw [eq]; ring_nf; positivity
      refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left h₂ ?_) le_rfl) ?_
      · rw [eq]; ring_nf; positivity
      · rw [eq]; apply sub_nonneg.mp; ring_nf; positivity
    · unfold coeff; rw [eq]; ring_nf; positivity
    · unfold deficit coeff; rw [eq]; ring_nf; positivity
  have h : 2*(m:ℚ)+4 ≤ n := by exact_mod_cast (show 2*m+4 ≤ n by omega)
  apply f.contradict (a := 2*m-1/2) (q := 2*m-2) (v := 17*m/6) h
  · rw [eq]; ring_nf; positivity
  · left
    constructor
    · rw [eq]; ring_nf; positivity
    · rw [eq]; apply sub_nonneg.mp; ring_nf; positivity
  · unfold coeff; rw [eq]; ring_nf; positivity
  · unfold deficit coeff; rw [eq]; ring_nf; positivity

set_option maxHeartbeats 2400000 in
theorem fringe_other {m n j b : ℕ} (hm : 24 ≤ m)
    (cases : j = 3 ∧ b ≤ 1 ∨ j = 2 ∧ b = 1 ∨ j = 1 ∧ b = 1)
    (f : feasible ((4*(m:ℚ)-j)*m+1) (4*m-j) (4*m-j-b) m n) : False := by
  let u : ℚ := m-24
  have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hm)
  have eq : (m:ℚ) = u+24 := by unfold u; ring
  have g : 2*(m:ℚ) ≤ n := by
    have z : 2*m-1+1 ≤ n := by
      apply f.rank_ge
      · rcases cases with ⟨rfl,hb⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          rw [eq] <;> ring_nf <;> positivity
      rw [Nat.cast_sub (show 1 ≤ 2*m by omega)]
      push_cast
      rw [eq]
      rcases cases with ⟨rfl,hb⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · interval_cases b <;> apply sub_pos.mp <;> ring_nf <;> positivity
      · apply sub_pos.mp; ring_nf; positivity
      · apply sub_pos.mp; ring_nf; positivity
    exact_mod_cast (show 2*m ≤ n by omega)
  apply f.contradict (a := 2*m-1/2) (q := 2*m-2) (v := 17*m/6+1/2) g
  · rw [eq]; ring_nf; positivity
  · left
    constructor
    · positivity
    rw [eq]
    rcases cases with ⟨rfl,hb⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · interval_cases b <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
    · apply sub_nonneg.mp; ring_nf; positivity
    · apply sub_nonneg.mp; ring_nf; positivity
  · unfold coeff
    rw [eq]
    rcases cases with ⟨rfl,hb⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring_nf <;> positivity
  · unfold deficit coeff
    rw [eq]
    rcases cases with ⟨rfl,hb⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · interval_cases b <;> ring_nf <;> positivity
    · ring_nf; positivity
    · ring_nf; positivity

#print axioms fringe_tight
#print axioms fringe_other
end Bounds558.Trace
