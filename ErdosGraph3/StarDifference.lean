import ErdosGraph3.StarBand

/-!
# The difference between double steps and single steps

Its kernel at odd period in characteristic two consists
of the vectors fixed by three steps. We use a sum over
the period in place of diagonalization.
-/

noncomputable section
namespace Bounds552.Two.Steps
variable {R : Type} [Ring R] (s : Steps R) {l : ℕ} {X : R}

def diff := s.w 2 - s.w 1
def thirds (l : ℕ) := (s.stride 3).band l

theorem fact : s.diff * s.p^2 = (s.p^3-1)*(s.p-1) := by
  have e : s.q*s.p^2 = s.p := by rw [pow_two,← mul_assoc,s.qp,one_mul]
  rw [diff,first,w,sub_mul,add_mul,add_mul,s.reverse_cancel,e]
  noncomm_ring

theorem diff_p : Commute s.diff s.p := by
  have h : Commute s.p (s.w 1) := by
    rw [first]; exact (Commute.refl _).add_right s.cm
  exact ((s.step_comm h 2).sub_right h).symm

theorem diff_comm (h : Commute X (s.w 1)) : Commute X s.diff :=
  (s.step_comm h 2).sub_right h

theorem thirds_comm (h : Commute X (s.w 1)) (l : ℕ) : Commute X (s.thirds l) := by
  apply band_comm
  rw [stride_w]
  exact s.step_comm h _

theorem fixed_diff (h : X*s.p^3 = X) : X*s.diff = 0 := by
  rw [← mul_one (X*s.diff),← s.cancel 2,← mul_assoc,
    mul_assoc X s.diff,s.fact,← mul_assoc X,mul_sub X, h,mul_one,sub_self,zero_mul,zero_mul]

theorem thirds_diff (per : s.p^(2*l+1) = 1) : s.thirds l * s.diff = 0 :=
  s.fixed_diff ((s.stride 3).band_fixed (s.stride_period per 3))

theorem diff_thirds (per : s.p^(2*l+1) = 1) : s.diff * s.thirds l = 0 := by
  rw [thirds,(s.band_p s.diff_p 3 l).eq]
  exact s.thirds_diff per

theorem band_two (per : s.p^(2*l+1) = 1) : s.diff * (s.stride 2).band l = 0 := by
  have h := (s.stride 2).band_fixed (s.stride_period per 2)
  have g := (s.stride 2).fixed_right h (l+1)
  change (s.stride 2).band l * (s.p^2)^(l+1) = _ at g
  rw [← pow_mul,show 2*(l+1) = 2*l+1+1 by omega,pow_succ,per,one_mul] at g
  rw [(s.band_p s.diff_p 2 l).eq]
  exact s.fixed_diff (s.fixed_right g 3)

theorem fixed_band (two : ∀ x : R, x+x = 0) (hx : X*s.p = X) (l : ℕ) :
    X*s.band l = X := by
  have a : X*s.q = X := by
    calc
      _ = (X*s.p)*s.q := by rw [hx]
      _ = X := by rw [mul_assoc,s.pq,mul_one]
  have b (n : ℕ) : X*s.q^n = X := by
    induction n with
    | zero => rw [pow_zero,mul_one]
    | succ n ih => rw [pow_succ,← mul_assoc,ih,a]
  induction l with
  | zero => rw [band,mul_one]
  | succ n ih =>
    rw [band,mul_add,ih,w,mul_add,s.fixed_right hx,b,two,add_zero]

theorem kernel (two : ∀ x : R, x+x = 0) (per : s.p^(2*l+1) = 1) (e : X*s.diff = 0) :
    X*s.thirds l = X := by
  let Y := X*(s.p^3-1)
  have z : Y*(s.p-1) = 0 := by
    unfold Y
    rw [mul_assoc,← s.fact,← mul_assoc,e,zero_mul]
  rw [mul_sub,mul_one,sub_eq_zero] at z
  have b := s.fixed_band two z l
  have h : Y = 0 := by
    have u := s.fixed_right (s.band_fixed per) 3
    have t : Commute (s.p^3) (s.band l) := by
      have c : Commute s.p (s.w 1) := by
        rw [first]; exact (Commute.refl _).add_right s.cm
      exact (s.band_comm c l).pow_left _
    rw [← b]
    unfold Y
    rw [mul_assoc,sub_mul,one_mul,t.eq,u,sub_self,mul_zero]
  unfold Y at h
  rw [mul_sub,mul_one,sub_eq_zero] at h
  exact (s.stride 3).fixed_band two h l

theorem kill (two : ∀ x : R, x+x = 0) (per : s.p^(2*l+1) = 1)
    (a : X*s.diff*s.diff = 0) : X*s.diff = 0 := by
  rw [← s.kernel two per a,mul_assoc,s.diff_thirds per,mul_zero]

theorem nonsingular (two : ∀ x : R, x+x = 0) (per : s.p^(2*l+1) = 1)
    (e : X*(s.diff*s.diff + s.thirds l) = 0) : X = 0 := by
  rw [mul_add,← mul_assoc] at e
  have f : X*s.diff*s.diff*s.diff = 0 := by
    have a := congrArg (fun y => y*s.diff) e
    simpa only [add_mul,mul_assoc,s.thirds_diff per,mul_zero,add_zero,zero_mul] using a
  have z := s.kill two per (s.kill two per f)
  rw [z,zero_mul,zero_add,s.kernel two per z] at e
  exact e

#print axioms nonsingular
end Bounds552.Two.Steps
