import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Abel

/-!
# Identities for a step and its inverse

The sums of opposite steps are polynomials in the first
such sum. An elementary telescoping identity produces
commuting matrices by averaging over half an odd period.
-/

noncomputable section
namespace Bounds552.Two
variable {R : Type} [Ring R]

structure Steps (R : Type) [Ring R] where
  p : R
  q : R
  pq : p*q = 1
  qp : q*p = 1

namespace Steps

variable (s : Steps R) {X : R} {l : ℕ}

def w (n : ℕ) := s.p^n + s.q^n

@[simp] theorem start : s.w 0 = 1 + 1 := by simp [w]
@[simp] theorem first : s.w 1 = s.p+s.q := by simp [w]
theorem cm : Commute s.p s.q := s.pq.trans s.qp.symm

theorem cancel (i : ℕ) : s.p^i * s.q^i = 1 := by
  rw [← s.cm.mul_pow,s.pq,one_pow]

theorem reverse_cancel (i : ℕ) : s.q^i * s.p^i = 1 := by
  rw [← s.cm.symm.mul_pow,s.qp,one_pow]

theorem ends (per : s.p^(2*l+1) = 1) : s.w (l+1) = s.w l := by
  have e : s.p^(l+1) * s.p^l = 1 := by
    rw [← pow_add,show l+1+l = 2*l+1 by omega,per]
  have a : s.p^(l+1) = s.q^l := by
    rw [← mul_one (s.p^(l+1)),← s.cancel l,← mul_assoc,e,one_mul]
  have b : s.q^(l+1) = s.p^l := by
    rw [← mul_one (s.q^(l+1)),← e,← mul_assoc,s.reverse_cancel,one_mul]
  rw [w,w,a,b,add_comm]

theorem rec_left (n : ℕ) : s.w 1 * s.w (n+1) = s.w (n+2) + s.w n := by
  have a : s.p * s.q^(n+1) = s.q^n := by rw [pow_succ',← mul_assoc,s.pq,one_mul]
  have b : s.q * s.p^(n+1) = s.p^n := by rw [pow_succ',← mul_assoc,s.qp,one_mul]
  rw [first,w,w,w,add_mul,mul_add,mul_add,a,b,pow_succ' _ (n+1),pow_succ' _ (n+1)]
  abel

theorem rec_right (n : ℕ) : s.w (n+1) * s.w 1 = s.w (n+2) + s.w n := by
  have e : Commute (s.w 1) (s.w (n+1)) := by
    rw [first,w]
    exact (Commute.add_right ((Commute.refl s.p).pow_right _) (s.cm.pow_right _)).add_left
      (Commute.add_right (s.cm.symm.pow_right _) ((Commute.refl s.q).pow_right _))
  rw [← e.eq,s.rec_left]

theorem step_comm (h : Commute X (s.w 1)) (i : ℕ) : Commute X (s.w i) := by
  induction i using Nat.twoStepInduction with
  | zero => rw [start]; exact (Commute.one_right X).add_right (Commute.one_right X)
  | one => exact h
  | more n a b =>
    rw [eq_sub_of_add_eq (s.rec_left n).symm]
    exact (h.mul_right b).sub_right a

def avg (Y : R) : ℕ → R
  | 0 => Y+Y
  | i+1 => avg Y i + s.w (i+1) * Y * s.w (i+1)

theorem telescope (Y : R) (n : ℕ) :
    s.w 1 * s.avg Y n - s.avg Y n * s.w 1 =
    s.w (n+1)*Y*s.w n - s.w n*Y*s.w (n+1) := by
  induction n with
  | zero => rw [avg,start]; noncomm_ring
  | succ n ih =>
    rw [avg,mul_add,add_mul,← mul_assoc,← mul_assoc,mul_assoc (s.w (n+1)*Y),
      s.rec_left,s.rec_right]
    rw [eq_add_of_sub_eq ih]
    noncomm_ring

theorem avg_comm (per : s.p^(2*l+1) = 1) (Y : R) : Commute (s.avg Y l) (s.w 1) := by
  have a := s.telescope Y l
  rw [s.ends per,sub_self] at a
  exact (sub_eq_zero.mp a).symm

#print axioms avg_comm
end Steps
end Bounds552.Two
