import ErdosGraph3.CubeChromaBlocks

/-!
# An exact recurrence for the two square counts

The signed degree doubles. The total monochromatic count
is multiplied by four and its signed difference by two.
These identities hold at every vertex, before averaging.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Chroma

open Bounds86.Shape Bounds86.Dense

variable {m n : ℕ} {f : Rules (Fin m)} {e : Fin n ≃ Fin 4 × Fin m}
  {i j : Fin m} {a c : Fin 4} {x : Finset (Fin n)} {b u v : ℝ}

theorem signed_step (h : Regular f b u v) (e : Fin n ≃ Fin 4 × Fin m) (x : Finset (Fin n)) :
    height (four e f) x = 2*b := by
  rw [four_height,← show 3*b+(-b) = 2*b by ring,← one_block (label (state e x))]
  exact sum_congr rfl fun i _ => by
    rw [pick]; split
    · exact h.swap.signed _
    exact h.signed _

theorem tally_step (h : Regular f b u v) (e : Fin n ≃ Fin 4 × Fin m) (x : Finset (Fin n)) :
    tally (four e f) x = 3*u+v := by
  rw [four_tally,← one_block (label (state e x))]
  exact sum_congr rfl fun i _ => by
    rw [pick]; split
    · exact h.zeros _
    exact h.ones _

theorem Regular.four (h : Regular f b u v) (e : Fin n ≃ Fin 4 × Fin m) :
    Regular (four e f) (2*b) (3*u+v) (3*v+u) where
  blind := four_blind h.blind _
  signed := signed_step h e
  ones := tally_step h e
  zeros := by rw [four_other]; exact tally_step h.swap e

def Model (n : ℕ) (b u v : ℝ) := ∃ f : Rules (Fin n), Regular f b u v

theorem times_four (h : Model m b u v) :
    Model (4*m) (2*b) (3*u+v) (3*v+u) := by
  obtain ⟨f,t⟩ := h
  exact ⟨_,t.four finProdFinEquiv.symm⟩

def front (r : ℕ) (u v : ℝ) := ((4:ℝ)^r * (u+v) + 2^r * (u-v))/2

theorem iterate (h : Model m b u v) (r : ℕ) :
    Model (4^r*m) (2^r*b) (front r u v) (front r v u) := by
  induction r with
  | zero =>
    have a (x y : ℝ) : front 0 x y = x := by unfold front; ring
    simpa only [pow_zero,one_mul,a] using h
  | succ r ih =>
    have a (x y : ℝ) : front (r+1) x y = 3*front r x y + front r y x := by
      unfold front; rw [pow_succ,pow_succ]; ring
    rw [a,a,show 4^(r+1)*m = 4*(4^r*m) by rw [pow_succ]; ring,
      show (2:ℝ)^(r+1)*b = 2*(2^r*b) by rw [pow_succ]; ring]
    exact times_four ih

theorem family {d : ℕ} (h : 4*d ≤ m) (r : ℕ) :
    Model (4^r*m) (2^r*(m-2*(d:ℝ)))
      (front r (((m:ℝ)-d)*(m-3*(d:ℝ))) ((d:ℝ)^2))
      (front r ((d:ℝ)^2) (((m:ℝ)-d)*(m-3*(d:ℝ)))) :=
  iterate ⟨_,base h⟩ r

theorem family_sum {d : ℕ} (h : 4*d ≤ m) (r : ℕ) :
    ∃ U V : ℝ, Model (4^r*m) (2^r*(m-2*(d:ℝ))) U V ∧
      U+V = (2^r*(m-2*(d:ℝ)))^2 := by
  refine ⟨_,_,family h r,?_⟩
  unfold front
  rw [mul_pow,← pow_mul,mul_comm r 2,pow_mul]
  norm_num
  ring

end Chroma

#print axioms Chroma.Regular.four
#print axioms Chroma.iterate
#print axioms Chroma.family
#print axioms Chroma.family_sum
end Bounds86
