import ErdosGraph3.PlaneLogSample

/-!
# Coefficient e for uniform linear families

For any c > exp(1), all sufficiently large n and every
linear family of at most n² blocks of size n, some set
meets every block between one and c log n times. First
delete points on overfull blocks, then cover the remaining
misses by the deterministic representative construction.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {n d q : ℕ} {a b c p t u v r x y z : ℝ}

def Solvable (n : ℕ) (x : ℝ) :=
  ∀ (P L : Type) [Fintype P] [Fintype L], ∀ (A : L → Finset P),
    Family A n → ∃ S : Finset P, Meets A S x

lemma allocate (w : exp 1 < c) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ 0 < r*c - r*exp 1*(1+a) - 2 := by
  obtain ⟨x,e,g⟩ := exists_between w
  let a := x/exp 1 - 1
  have l : 0 < a := sub_pos.mpr ((one_lt_div (exp_pos _)).mpr e)
  have u : exp 1*(1+a) = x := by
    rw [show 1+a=x/exp 1 by unfold a;ring,mul_div_cancel₀ _ (exp_pos _).ne']
  let r := 3/(c-x)
  have y : 0 < c-x := sub_pos.mpr g
  have j : r*(c-x) = 3 := div_mul_cancel₀ _ y.ne'
  refine ⟨a,r,l,by unfold r;positivity,?_⟩
  rw [mul_assoc r,u]
  linarith

theorem uniform (w : exp 1 < c) :
    ∀ᶠ n : ℕ in atTop, Solvable n (c*log n) := by
  obtain ⟨a,r,l,y,j⟩ := allocate w
  obtain ⟨d,t,g,o,q⟩ := parameters l
  filter_upwards [eventual l o q,scale (r+exp r) j] with n e m
  obtain ⟨h,b⟩ := e
  intro P L _ _ A hA
  obtain ⟨S,f⟩ := hA.alteration h.sample b g h.rate_le y
  refine ⟨S,f.weaken ?_⟩
  rw [cap,h.mean]
  apply le_of_mul_le_mul_left _ y
  rw [mul_add r, mul_add r 1,mul_div_cancel₀ _ y.ne']
  linarith only [m]
#print axioms allocate
#print axioms uniform
end Bounds1159
