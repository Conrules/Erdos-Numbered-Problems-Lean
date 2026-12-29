import ErdosGraph3.CubeMosaicFill

/-!
# Exact one-color counts within a level

Start with 4ʳ leaves of signed degree k. Add a total of 2h
directions, using at most 2d per leaf and leaving at most
one partially filled leaf. The signed difference of areas
has a single remainder term.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Mosaic

open Bounds86.Chroma Bounds86.Shape

variable {k d r h c n : ℕ} {b w : ℝ}

def gap (r k d h : ℕ) : ℝ :=
  (4^r*(k:ℝ)^2-2*d*h+2*cost d h)/2^r

theorem new_gap (k r : ℕ) {z : Fin 4 → ℕ}
    (hz : ∑ a, z a = h) (hc : ∑ a, cost d (z a) = cost d h) :
    (∑ a, gap r k d (z a))/2 = gap (r+1) k d h := by
  have u : ∑ a, (z a : ℝ) = h := by exact_mod_cast hz
  simp only [gap,div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,hc,u,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  rw [pow_succ,pow_succ]
  ring

theorem new_size (k r : ℕ) {z : Fin 4 → ℕ} (hz : ∑ a, z a = h) :
    ∑ a, (4^r*k+2*z a) = 4^(r+1)*k+2*h := by
  simp only [sum_add_distrib,← mul_sum,hz,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [pow_succ]
  ring

theorem construct (p : 0 < k) (l : 2*d ≤ k) (u : h ≤ 4^r*d) :
    Instance (4^r*k+2*h) (2^r*(k:ℝ)) (gap r k d h) := by
  induction r generalizing h with
  | zero =>
    simp only [pow_zero,one_mul] at u ⊢
    have t : gap 0 k d h = (k:ℝ)^2-2*(h:ℝ)^2 := by rw [gap,cost_base u]; ring
    rw [t]
    exact start (by omega)
  | succ r ih =>
    have zc : h ≤ 4*(4^r*d) := by rw [pow_succ] at u; convert u using 1; ring
    obtain ⟨z,a,s,c⟩ := allocate (dvd_mul_left d (4^r)) zc
    rw [← new_gap k r s c,← new_size k r s,pow_succ',mul_assoc]
    exact join (m := fun i => 4^r*k+2*z i) (fun _ => by positivity) fun i => ih (a i)

end Mosaic

#print axioms Mosaic.new_gap
#print axioms Mosaic.new_size
#print axioms Mosaic.construct
end Bounds86
