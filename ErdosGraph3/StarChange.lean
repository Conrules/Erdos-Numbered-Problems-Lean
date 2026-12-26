import ErdosGraph3.StarDifference

/-!
# Changing the coefficient ring for the step identities
-/

noncomputable section
namespace Bounds552.Two.Steps
variable {R S : Type} [Ring R] [Ring S] (s : Steps R) (f : R →+* S)

def over : Steps S := ⟨f s.p,f s.q,by rw [← map_mul,s.pq,map_one],
  by rw [← map_mul,s.qp,map_one]⟩

theorem over_period {k : ℕ} (h : s.p^k = 1) : (s.over f).p^k = 1 := by
  change (f s.p)^k = 1
  rw [← map_pow,h,map_one]

theorem map_w (i : ℕ) : f (s.w i) = (s.over f).w i := by
  rw [w,map_add,map_pow,map_pow]; rfl

theorem map_diff : f s.diff = (s.over f).diff := by
  rw [diff,map_sub,map_w,map_w]; rfl

theorem map_band (k l : ℕ) : f ((s.stride k).band l) = ((s.over f).stride k).band l := by
  induction l with
  | zero => rw [band,band,map_one]
  | succ l ih => rw [band,band,map_add,ih,stride_w,stride_w,map_w]

theorem map_thirds (l : ℕ) : f (s.thirds l) = (s.over f).thirds l := s.map_band f 3 l

theorem map_avg (X : R) (l : ℕ) : f (s.avg X l) = (s.over f).avg (f X) l := by
  induction l with
  | zero => rw [avg,avg,map_add]
  | succ l ih => rw [avg,avg,map_add,ih,map_mul,map_mul,map_w]

theorem avg_diff (two : ∀ x : R, x+x = 0) {l : ℕ} (per : s.p^(2*l+1) = 1) :
    s.avg s.diff l = s.diff := by
  have u : Commute s.diff (s.w 1) := (s.diff_comm (Commute.refl _)).symm
  have h := s.avg_left u 1 l
  have a (n : ℕ) : (2*n+1) • (1 : R) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega,add_nsmul _ _ 2,two_nsmul,ih,two,add_zero]
  rw [mul_one,s.square_avg,a,mul_add,s.band_two per,zero_add,mul_one] at h
  exact h

#print axioms avg_diff
end Bounds552.Two.Steps
