import ErdosGraph3.BoxTerminal

/-!
# Quadratic estimates for the last stage of a box expansion

Write r = (n−2m)₊. Each ordinary expansion adds a term at
least r+1 until termination. If the main coordinate can jump
by t at a time, the quadratic part drops from at least r²/4
to at most r²/(4t), with an additive cost at most r.
-/

namespace Bounds609.Box

variable {n m t : ℕ}

theorem Z_affine (n : ℕ) (hm : 0 < m) : n-m+1 ≤ Z n m := by
  induction h : n-m generalizing m with
  | zero => exact Z_pos n m
  | succ k ih =>
    have h₁ := ih (m := m+1) (by omega) (by omega)
    rw [Z_eq hm (by omega : m < n)]
    have h₂ := Z_pos n (2*m)
    omega

theorem Z_quadratic (n : ℕ) (hm : 0 < m) :
    4*(n-m+1)+(n-2*m)^2 ≤ 4*Z n m := by
  induction h : n-m generalizing m with
  | zero =>
    rw [show n-2*m = 0 by omega,pow_two]
    have := Z_pos n m
    omega
  | succ k ih =>
    have h₁ := ih (m := m+1) (by omega) (by omega)
    rw [Z_eq hm (by omega : m < n)]
    have h₂ := Z_affine n (show 0 < 2*m by omega)
    by_cases hr : 2*(m+1) ≤ n
    · rw [show n-2*m = n-2*(m+1)+2 by omega] at h₂ ⊢
      linarith only [h₁,h₂]
    have := Nat.pow_le_pow_left (show n-2*m ≤ 1 by omega) 2
    by_cases hz : n ≤ 2*m
    · rw [show n-2*m = 0 by omega]
      omega
    omega

theorem terminal_square (ht : 5 ≤ t) (hn : 2*t ≤ n) (hm : 0 < m) (hu : m ≤ n)
    (h : (t+3)*(n-2*m) ≤ n) :
    ∃ d, Lift n m d ∧ 4*t*d ≤ 4*t*(n-m+1+(n-2*m))+(n-2*m)^2 := by
  induction hq : n-m using Nat.strong_induction_on generalizing m with
  | h q ih =>
    by_cases hl : n ≤ 2*m
    · refine ⟨n-m+1,endgame (by omega) hl,?_⟩
      rw [show n-2*m = 0 by omega,hq]
      simp
    let r := n-2*m
    let s := n-2*(m+t)
    have he : n = 2*m+r := by unfold r; omega
    have hm' : m+t ≤ n := by omega
    have hr : (t+3)*(n-2*(m+t)) ≤ n :=
      (Nat.mul_le_mul_left _ (show n-2*(m+t) ≤ n-2*m by omega)).trans h
    obtain ⟨d,hd,hcost⟩ := ih (n-(m+t)) (by omega) (by omega) hm' hr rfl
    refine ⟨d+(t+r),advance ht (by omega) h he hd,?_⟩
    have he' : q = (n-(m+t))+t := by omega
    have hs : s^2 + 4*t*s ≤ r^2 := by
      rcases le_or_gt (2*(m+t)) n with ha|ha
      · rw [show r = s+2*t by unfold r s; omega]
        nlinarith
      rw [show s = 0 by unfold s; omega]
      simp
    rw [he']
    unfold s r at *
    linarith only [hs,hcost]

#print axioms Z_quadratic
#print axioms terminal_square
end Bounds609.Box
