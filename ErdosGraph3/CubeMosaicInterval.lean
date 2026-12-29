import ErdosGraph3.CubeMosaicGrid

/-!
# Filling all dimensions compatible with the parity

Consecutive recursion levels join without a gap. For b = 2ʳk,
the construction covers every n of the same parity as b
from b to 4ʳ(k + 2⌊k/2⌋).
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Mosaic

open Bounds86.Chroma Bounds86.Shape

variable {k d r h c n : ℕ} {b w : ℝ}

theorem level (p : 0 < k) (l : 4^r*k ≤ n)
    (u : n ≤ 4^r*(k+2*(k/2))) (t : n%2 = (4^r*k)%2) :
    ∃ w, Instance n (2^r*(k:ℝ)) w := by
  let j := (n-4^r*k)/2
  have e : 4^r*k + 2*j = n := by unfold j; omega
  have z : 4^r*(k+2*(k/2)) = 4^r*k+2*(4^r*(k/2)) := by ring
  have w := construct p (Nat.mul_div_le k 2) (show j ≤ 4^r*(k/2) by omega)
  rw [e] at w
  exact ⟨_,w⟩

theorem interval (p : 0 < k) (l : 2^r*k ≤ n)
    (u : n ≤ 4^r*(k+2*(k/2))) (t : n%2 = (2^r*k)%2) :
    ∃ w, Instance n (2^r*(k:ℝ)) w := by
  induction r generalizing k with
  | zero =>
    simp only [pow_zero,one_mul] at l u t ⊢
    simpa only [pow_zero,one_mul] using level (r := 0) p (by simpa using l)
      (by simpa using u) (by simpa using t)
  | succ r ih =>
    by_cases a : 4^(r+1)*k ≤ n
    · refine level p a u (t.trans ?_)
      rw [pow_succ',pow_succ' 4, mul_assoc, mul_assoc 4]
      omega
    have b : 4^r*(2*k+2*(2*k/2)) = 4^(r+1)*k := by
      rw [Nat.mul_div_cancel_left k (by decide : 0 < 2),pow_succ]
      ring
    rw [pow_succ,mul_assoc] at l t
    have e := ih (k := 2*k) (by omega) l (by omega) t
    push_cast at e
    rw [pow_succ,mul_assoc]
    exact e

theorem Instance.graph (t : Instance n b w) :
    ∃ H : Graph n, H ≤ cube n ∧
      4*(H.edgeSet.ncard : ℝ) = 2^n*(n+b) ∧
      8*(mono H : ℝ) = 2^n * (b^2-n) ∧
      16*(squareCount H : ℝ) = 2^n*(b^2+w-n-b) := by
  obtain ⟨f,s,v,u,d⟩ := t
  have a := constant_mean _ v
  rw [mean_height] at a
  refine ⟨realize s,realize_sub _,?_,?_,?_⟩
  · have e := magnitude (realize_sub s)
    rw [realize_rule] at e
    linarith only [e,congrArg (fun x => (2:ℝ)^n*x) a]
  · rw [total_count,realize_rule,u]
  rw [show (16:ℝ) = 2*8 by norm_num,mul_assoc,single_count,realize_rule,
    mul_left_comm]
  congr 1
  linarith only [a,u,d]

end Mosaic

#print axioms Mosaic.level
#print axioms Mosaic.interval
#print axioms Mosaic.Instance.graph
end Bounds86
