import ErdosGraph3.CubeDirectionalGram

/-!
# A weighted second moment inequality

Nonnegative coefficients allow each alternating face to be discarded
with the favorable sign. When all coefficients are at most one,
the entire error is paid by the normalized monochromatic count.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Directional

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {g : Rules (Fin n)} {H : Graph n}
  {w : Fin n → ℝ}

def form (g : Rules (Fin n)) (w : Fin n → ℝ) (x : Finset (Fin n)) :=
  ∑ i, w i * sign (g i x)

theorem linear (g : Rules (Fin n)) (w : Fin n → ℝ) :
    (uniform _).E (form g w) = ∑ i, w i * bias g i := by
  unfold form
  rw [mean_sum univ (fun i x => w i * sign (g i x))]
  simp only [(uniform _).left,bias]

theorem quadratic (g : Rules (Fin n)) (w : Fin n → ℝ) :
    (uniform _).E (fun x => (form g w x)^2) =
      ∑ i, ∑ j, w i * w j * inner g i j := by
  have s (x) : (form g w x)^2 =
      ∑ i, ∑ j, w i * w j * (sign (g i x) * sign (g j x)) := by
    simp only [form,pow_two,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [s,mean_sum,(uniform _).left,inner]

theorem weighted (b : Blind univ g) (p : ∀ i, 0 ≤ w i) :
    (∑ i, w i * bias g i)^2 ≤ (∑ i, (w i)^2) +
      ∑ i, ∑ j, w i * w j * faces g i j := by
  have h := (uniform _).sq (form g w)
  rw [linear,quadratic] at h
  refine h.trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have d : w i ^ 2 = ∑ j, w i * w j * (if i = j then 1 else 0) := by
    simp [mul_ite,sq]
  rw [d,← sum_add_distrib]
  exact sum_le_sum fun j _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (gram b i j) (mul_nonneg (p i) (p j))

theorem bounded (b : Blind univ g) (p : ∀ i, 0 ≤ w i) (u : ∀ i, w i ≤ 1) :
    (∑ i, w i * bias g i)^2 ≤ (∑ i, (w i)^2) + pairs (faces g) univ := by
  refine (weighted b p).trans (add_le_add le_rfl ?_)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_of_le_one_left (faces_nn _ _ _) (mul_le_one₀ (u i) (p j) (u j))

end Directional

#print axioms Directional.linear
#print axioms Directional.quadratic
#print axioms Directional.weighted
#print axioms Directional.bounded
end Bounds86
