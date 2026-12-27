import ErdosGraph3.BoxGridCost

/-!
# A grid majorant for the improved box construction

At a coordinate m between 7n/16 and 7n/8, choose a jump
depending on the current gap and charge the result against
twice the grid average. At all earlier coordinates use the
ordinary step. The two children stay below 7n/8.
-/

namespace Bounds609.Box
open Finset
variable {n L h m : ℕ}

theorem grid_end (hl : 5 ≤ L) (hn : 2*L ≤ n) (hp : 16*L*h ≤ n)
    (hm : 0 < m) (ha : 7*n ≤ 16*m) (hu : 8*m ≤ 7*n) :
    ∃ d, Lift n m d ∧ L*d ≤ 2*grid n L h m := by
  obtain ⟨t,ht,hs,he,hq⟩ := jump_size hl (by omega : 8*(n-2*m) ≤ n)
  obtain ⟨d,hd,hc⟩ := terminal_square ht (by omega) hm (by omega) he
  have h₁ := grid_affine hp ha hu
  have h₂ := grid_quadratic hp ht hq
  have h₃ : 4*(∑ i ∈ range (L+1), (n-i*h-m+1)) +
      (∑ i ∈ range (L+1), (n-i*h-2*m)^2) ≤ 4*grid n L h m := by
    unfold grid
    rw [mul_sum,← sum_add_distrib,mul_sum]
    exact sum_le_sum (fun i _ => Z_quadratic _ hm)
  refine ⟨d,hd,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*t)
  linarith only [Nat.mul_le_mul_left L hc,Nat.mul_le_mul_left (4*t) h₁,
    h₂,Nat.mul_le_mul_left (2*t) h₃]

theorem grid_lift (hl : 5 ≤ L) (hn : 2*L ≤ n) (hp : 16*L*h ≤ n)
    (hm : 0 < m) (hu : 8*m ≤ 7*n) :
    ∃ d, Lift n m d ∧ L*d ≤ 2*grid n L h m := by
  induction hq : n-m using Nat.strong_induction_on generalizing m with
  | h q ih =>
    rcases le_or_gt (7*n) (16*m) with ha|ha
    · exact grid_end hl hn hp hm ha hu
    obtain ⟨u,hu,h₁⟩ := ih (n-(m+1)) (by omega) (by omega) (by omega) rfl
    obtain ⟨v,hv,h₂⟩ := ih (n-2*m) (by omega) (by omega) (by omega) rfl
    refine ⟨u+v,Box.split hu hv,?_⟩
    rw [grid_split hp hm (by omega)]
    linarith only [h₁,h₂]

theorem grid_root (hl : 5 ≤ L) (hn : 2^(320*L+21) ≤ n) :
    ∃ d, Lift n 1 d ∧ L*d ≤ 4*Z n 1 := by
  have := (linear_pow _).trans hn
  obtain ⟨h,hp,ha⟩ := grid_exists hl hn
  obtain ⟨d,hd,hc⟩ := grid_lift hl (by omega) hp (by decide : 0 < 1) (by omega)
  exact ⟨d,hd,by omega⟩

#print axioms grid_lift
#print axioms grid_root
end Bounds609.Box
