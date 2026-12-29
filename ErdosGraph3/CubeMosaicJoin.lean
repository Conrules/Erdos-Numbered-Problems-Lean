import ErdosGraph3.CubeMosaicIndependent

/-!
# A closure law for sharp two-color examples

Each input has the same signed degree b and attains the
lower bound b² with replacement. The output has degree 2b,
also attains the bound, and its signed difference of areas
is half the sum of the four input differences.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Mosaic

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {m : Fin 4 → ℕ} {n : ℕ} {e : Layout n m} {f : Parts m}
  {a c : Fin 4} {x : Finset (Fin n)} {b u v : ℝ}

def Instance (n : ℕ) (b w : ℝ) := ∃ f : Rules (Fin n),
  Blind univ f ∧ (∀ x, height f x = b) ∧
    area f + area (other f) = b^2 ∧ area f - area (other f) = w

theorem start {k d : ℕ} (l : 2*d ≤ k) :
    Instance (k+2*d) k ((k:ℝ)^2-2*(d:ℝ)^2) := by
  have t := base (show 4*d ≤ k+2*d by omega)
  refine ⟨_,t.blind,fun x => ?_,?_,?_⟩
  · rw [t.signed]
    push_cast
    ring
  all_goals
    rw [t.counts.2.1,t.counts.2.2]
    push_cast
    ring

theorem height_double (h : ∀ a x, height (f a) x = b)
    (e : Layout n m) (x : Finset (Fin n)) : height (assemble e f) x = 2*b := by
  rw [height_sum,← show 3*b+(-b) = 2*b by ring,← one_block (label (color e x))]
  refine sum_congr rfl fun a _ => ?_
  rw [pick]
  split
  · simp only [height,other,sign_other,sum_neg_distrib]
    exact congrArg Neg.neg (h a _)
  exact h a _

theorem combined (p : ∀ a, 0 < m a) (e : Layout n m) (f : Parts m) :
    area (assemble e f) + area (other (assemble e f)) =
      ∑ a, (area (f a) + area (other (f a))) ∧
    2*(area (assemble e f) - area (other (assemble e f))) =
      ∑ a, (area (f a) - area (other (f a))) := by
  rw [opposite]
  have u := area_sum p e f
  have v := area_sum p e (fun a => other (f a))
  simp only [twice,sum_add_distrib,← mul_sum] at u v
  rw [sum_add_distrib,sum_sub_distrib]
  constructor <;> linarith only [u,v]

theorem join {w : Fin 4 → ℝ} (p : ∀ a, 0 < m a)
    (t : ∀ a, Instance (m a) b (w a)) :
    Instance (∑ a, m a) (2*b) ((∑ a, w a)/2) := by
  choose f r s q d using t
  let e : Layout (∑ a, m a) m := layout rfl
  refine ⟨_,blind r e,height_double s e,?_,?_⟩
  · rw [(combined p e f).1]
    simp only [q,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have u := (combined p e f).2
  simp only [d] at u
  linarith only [u]

end Mosaic

#print axioms Mosaic.start
#print axioms Mosaic.height_double
#print axioms Mosaic.combined
#print axioms Mosaic.join
end Bounds86
