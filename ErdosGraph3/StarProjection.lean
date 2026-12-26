import ErdosGraph3.StarOddTrace

/-!
# Projection to the vectors constant on each cycle

Use E = (I + W) Q, where Q sums every third step over a
full period and W sums the two single steps. Thus E is
three times a full period sum. Its normalization gives
a projection. We keep all coefficients integral here.
-/

noncomputable section
namespace Bounds552.Two.Steps
variable {R : Type} [Ring R] (s : Steps R) {l : ℕ} {X : R}

def total (l : ℕ) := (1+s.w 1) * s.thirds l
def test (l : ℕ) := (2*l+1) • (1+s.w 1) - s.total l

theorem total_comm (h : Commute X (s.w 1)) (n : ℕ) : Commute X (s.total n) :=
  ((Commute.one_right _).add_right h).mul_right (s.thirds_comm h n)

theorem test_comm (h : Commute X (s.w 1)) (n : ℕ) : Commute X (s.test n) :=
  (((Commute.one_right _).add_right h).smul_right _).sub_right (s.total_comm h n)

theorem fixed_both (h : X*s.p = X) : X*s.q = X := by
  calc
    _ = (X*s.p)*s.q := by rw [h]
    _ = X := by rw [mul_assoc,s.pq,mul_one]

theorem band_count (h : X*s.p = X) (n : ℕ) : X*s.band n = (2*n+1) • X := by
  have b (i : ℕ) : X*s.q^i = X := by
    induction i with
    | zero => rw [pow_zero,mul_one]
    | succ i ih => rw [pow_succ,← mul_assoc,ih,s.fixed_both h]
  induction n with
  | zero => simp [band]
  | succ n ih =>
    rw [band,mul_add,ih,w,mul_add,s.fixed_right h,b,
      show 2*(n+1)+1 = 2*n+1+2 by omega,add_nsmul _ _ 2,two_nsmul]

theorem total_count (h : X*s.p = X) (n : ℕ) :
    X*s.total n = (3*(2*n+1)) • X := by
  have b : X * (1+s.w 1) = (3 : ℕ) • X := by
    rw [first,mul_add,mul_one,mul_add,h,s.fixed_both h,show (3:ℕ) = 1+2 by decide,
      add_nsmul,one_nsmul,two_nsmul]
  rw [total,← mul_assoc,b,smul_mul_assoc,thirds,
    (s.stride 3).band_count (s.fixed_right h 3),mul_smul]

theorem total_fixed (per : s.p^(2*l+1) = 1) : s.total l * s.p = s.total l := by
  have t : s.thirds l*s.p^3 = s.thirds l :=
    (s.stride 3).band_fixed (s.stride_period per _)
  have a : s.thirds l*s.p^2 = s.thirds l*s.q := by
    have h := congrArg (fun z => z*s.q) t
    change s.thirds l*s.p^3*s.q = _ at h
    rwa [show (3:ℕ) = 2+1 by decide,pow_succ,← mul_assoc (s.thirds l),mul_assoc _ s.p s.q,s.pq,mul_one] at h
  have e : Commute (1+s.w 1) (s.thirds l) :=
    s.thirds_comm ((Commute.one_left _).add_left (Commute.refl _)) _
  rw [total,e.eq,first,mul_add,mul_one,mul_add,add_mul,add_mul,
    mul_assoc _ s.p s.p,← pow_two,a,mul_assoc _ s.q s.p,s.qp,mul_one]
  abel

theorem total_sq (per : s.p^(2*l+1) = 1) :
    s.total l * s.total l = (3*(2*l+1)) • s.total l :=
  s.total_count (s.total_fixed per) l

theorem test_kill (per : s.p^(2*l+1) = 1) : s.test l * s.thirds l = 0 := by
  have a : s.thirds l * s.thirds l = (2*l+1) • s.thirds l :=
    (s.stride 3).band_count ((s.stride 3).band_fixed (s.stride_period per _)) l
  rw [test,total,sub_mul,smul_mul_assoc,mul_assoc,a,mul_smul_comm,sub_self]

theorem test_zero (h : X*s.p = X) (n : ℕ) : X*s.test n = 0 := by
  have a := (s.stride 3).band_count (s.fixed_right h 3) n
  have e : Commute (1+s.w 1) (s.thirds n) :=
    s.thirds_comm ((Commute.one_left _).add_left (Commute.refl _)) _
  rw [test,total,e.eq,mul_sub,mul_smul_comm,← mul_assoc X (s.thirds _),
    thirds,a,smul_mul_assoc,sub_self]

theorem total_double (per : s.p^(2*l+1) = 1) :
    s.total l * s.w 2 = s.total l + s.total l := by
  have a := s.total_fixed per
  rw [w,mul_add,pow_two,pow_two,← mul_assoc,← mul_assoc,a,a,s.fixed_both a,s.fixed_both a]

#print axioms total_sq
#print axioms test_kill
end Bounds552.Two.Steps
