import ErdosGraph3.StarSteps

/-!
# Sums over an odd period

For any step p with p^(2l+1) = 1 the sum of the powers
from -l to l is fixed on multiplication by p. We shall
also use it for the second and third powers of p.
-/

noncomputable section
namespace Bounds552.Two.Steps
variable {R : Type} [Ring R] (s : Steps R) {l : ℕ} {X : R}

def stride (k : ℕ) : Steps R := ⟨s.p^k,s.q^k,s.cancel k,s.reverse_cancel k⟩

theorem stride_w (k n : ℕ) : (s.stride k).w n = s.w (k*n) := by
  simp only [stride,w,pow_mul]

theorem stride_period (per : s.p^(2*l+1) = 1) (k : ℕ) :
    (s.stride k).p^(2*l+1) = 1 := by
  change (s.p^k)^(2*l+1) = 1
  rw [← pow_mul,mul_comm,pow_mul,per,one_pow]

def band : ℕ → R
  | 0 => 1
  | n+1 => band n + s.w (n+1)

theorem band_comm (h : Commute X (s.w 1)) (n : ℕ) : Commute X (s.band n) := by
  induction n with
  | zero => rw [band]; exact Commute.one_right _
  | succ n ih => rw [band]; exact ih.add_right (s.step_comm h _)

theorem band_p (h : Commute X s.p) (k n : ℕ) : Commute X ((s.stride k).band n) := by
  have b : Commute X s.q := by
    show X*s.q = s.q*X
    rw [← one_mul (X*s.q),← s.qp,mul_assoc,← mul_assoc s.p X,← h.eq,
      mul_assoc X,s.pq,mul_one]
  apply band_comm
  rw [stride_w,w]
  exact (h.pow_right _).add_right (b.pow_right _)

theorem difference (n : ℕ) : s.band n * s.p = s.band n + (s.p^(n+1) - s.q^n) := by
  induction n with
  | zero => rw [band,one_mul,pow_one,pow_zero]; abel
  | succ n ih =>
    have a : s.q^(n+1)*s.p = s.q^n := by rw [pow_succ,mul_assoc,s.qp,mul_one]
    rw [band,add_mul,ih,w,add_mul,a,pow_succ s.p (n+1),← pow_succ]
    abel

theorem band_fixed (per : s.p^(2*l+1) = 1) : s.band l * s.p = s.band l := by
  rw [difference,show s.p^(l+1) = s.q^l by
    rw [← mul_one (s.p^(l+1)),← s.cancel l,← mul_assoc,← pow_add,
      show l+1+l = 2*l+1 by omega,per,one_mul],sub_self,add_zero]

theorem fixed_right {Y : R} (h : Y*s.p = Y) (n : ℕ) : Y*s.p^n = Y := by
  induction n with
  | zero => rw [pow_zero,mul_one]
  | succ n ih => rw [pow_succ,← mul_assoc,ih,h]

theorem delta (n : ℕ) :
    s.w n * s.w n = (s.stride 2).w n + (1+1) := by
  rw [stride_w,two_mul,w,w,pow_add,pow_add,add_mul,mul_add,mul_add,s.cancel,s.reverse_cancel]
  abel

theorem square_avg (n : ℕ) :
    s.avg 1 n = (s.stride 2).band n + (2*n+1) • (1 : R) := by
  induction n with
  | zero => simp [band,avg]
  | succ n ih =>
    rw [avg,ih,band,mul_one,delta,show 2*(n+1)+1 = 2*n+1+2 by omega,add_nsmul _ _ 2,two_nsmul]
    abel

theorem avg_left (h : Commute X (s.w 1)) (Y : R) (n : ℕ) :
    s.avg (X*Y) n = X*s.avg Y n := by
  induction n with
  | zero => rw [avg,avg,mul_add]
  | succ n ih =>
    rw [avg,avg,ih,mul_add,← mul_assoc (s.w (n+1)),← (s.step_comm h _).eq,
      mul_assoc X,mul_assoc X]

theorem avg_right (h : Commute X (s.w 1)) (Y : R) (n : ℕ) :
    s.avg (Y*X) n = s.avg Y n*X := by
  induction n with
  | zero => rw [avg,avg,add_mul]
  | succ n ih =>
    rw [avg,avg,ih,add_mul,mul_assoc (s.w (n+1)),mul_assoc Y,
      (s.step_comm h _).eq,← mul_assoc Y,← mul_assoc,← mul_assoc]

theorem avg_sub (X Y : R) (n : ℕ) :
    s.avg (X-Y) n = s.avg X n - s.avg Y n := by
  induction n with
  | zero => rw [avg,avg,avg]; abel
  | succ n ih => rw [avg,avg,avg,ih,mul_sub,sub_mul]; abel

#print axioms square_avg
end Bounds552.Two.Steps
