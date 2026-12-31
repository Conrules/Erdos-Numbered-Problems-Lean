import ErdosGraph3.BicliqueCodeCubic

/-!
# A cubic bound on the number of binary rows

For the polynomial (z−q)(z+p)² the off-diagonal entries
contribute nonpositively when all pairwise inner products
are at most q. The moment estimates give a lower bound
on the same sum including its diagonal.
-/

noncomputable section
namespace Bounds560.Code
open Finset Real
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {v : V → W → ℝ}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ}

def poly (p q z : ℝ) := (z-q)*(z+p)^2

lemma expand (p q z : ℝ) :
    poly p q z = z^3 + (2*p-q)*z^2 + (p^2-2*p*q)*z - q*p^2 := by
  unfold poly
  ring

theorem lower (s : Signs v) (X : Finset V) (Y : Finset W)
    (a : 0 ≤ 2*p-q) (b : 0 ≤ (#Y:ℝ) + (p^2-2*p*q)) :
    ((2*p-q) * #Y - q*p^2) * (#X:ℝ)^2 ≤
      ∑ x ∈ X, ∑ y ∈ X, poly p q (dot Y v x y) := by
  have g := second s X Y
  have c := third s X Y
  have h := mul_nonneg b (first X Y v)
  simp only [expand,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left g a,c,h]

theorem upper (s : Signs v) (h : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dot Y v x y ≤ q)
    (p : ℝ) :
    (∑ x ∈ X, ∑ y ∈ X, poly p q (dot Y v x y)) ≤ (#X:ℝ) * poly p q (#Y) := by
  have l (x : V) (i : x ∈ X) :
      (∑ y ∈ X, poly p q (dot Y v x y)) ≤ poly p q (#Y) := by
    rw [←sum_erase_add _ _ i,self s]
    refine add_le_of_nonpos_left (sum_nonpos fun y j => ?_)
    obtain ⟨e,k⟩ := mem_erase.mp j
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h x i y k e.symm)) (sq_nonneg _)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum l
#print axioms lower
#print axioms upper
end Bounds560.Code
