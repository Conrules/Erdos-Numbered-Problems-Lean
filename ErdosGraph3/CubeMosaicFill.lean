import ErdosGraph3.CubeMosaicJoin

/-!
# Concentrating the unused capacity in one part

Fill four bins of equal capacity c in order. When d divides c,
the remainder h mod d can occur in at most one of the bins.
This will preserve the exact correction from a single partially
filled base block throughout the recursion.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Mosaic

open Bounds86.Chroma Bounds86.Shape

variable {k d r h c n : ℕ} {b w : ℝ}

def cost (d h : ℕ) : ℝ := (h%d : ℕ)*((d:ℝ)-(h%d : ℕ))

theorem cost_zero (d : ℕ) : cost d 0 = 0 := by simp [cost]

theorem cost_base (l : h ≤ d) : cost d h = (h:ℝ)*(d-h : ℝ) := by
  rcases l.eq_or_lt with rfl|p
  · simp [cost]
  rw [cost,Nat.mod_eq_of_lt p]

theorem cost_shift (u : d ∣ c) (h : ℕ) : cost d (c+h) = cost d h := by
  have t : (c+h)%d = h%d := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd u,zero_add,Nat.mod_mod]
  simp only [cost,t]

theorem cost_top (u : d ∣ c) : cost d c = 0 := by simp [cost,Nat.mod_eq_zero_of_dvd u]

theorem cost_cap (d h : ℕ) : 4*cost d h ≤ (d:ℝ)^2 := by
  rw [cost]
  nlinarith only [sq_nonneg ((d:ℝ)-2*(h%d : ℕ))]

theorem allocate (u : d ∣ c) (l : h ≤ 4*c) :
    ∃ z : Fin 4 → ℕ, (∀ a, z a ≤ c) ∧ ∑ a, z a = h ∧ ∑ a, cost d (z a) = cost d h := by
  by_cases t : h ≤ c
  · refine ⟨![h,0,0,0],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [t]
    all_goals simp [Fin.sum_univ_four,cost_zero]
  by_cases p : h ≤ 2*c
  · refine ⟨![c,h-c,0,0],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp; omega
    · simp [Fin.sum_univ_four]; omega
    simp [Fin.sum_univ_four,cost_zero,cost_top u]
    exact (cost_shift u (h-c)).symm.trans (congrArg _ (by omega))
  by_cases q : h ≤ 3*c
  · refine ⟨![c,c,h-2*c,0],?_,?_,?_⟩
    · intro i; fin_cases i <;> simp; omega
    · simp [Fin.sum_univ_four]; omega
    simp [Fin.sum_univ_four,cost_zero,cost_top u]
    rw [← cost_shift u (h-2*c),← cost_shift u (c+(h-2*c))]
    congr 1; omega
  refine ⟨![c,c,c,h-3*c],?_,?_,?_⟩
  · intro i; fin_cases i <;> simp; omega
  · simp [Fin.sum_univ_four]; omega
  simp [Fin.sum_univ_four,cost_top u]
  rw [← cost_shift u (h-3*c),← cost_shift u (c+(h-3*c)),← cost_shift u (c+(c+(h-3*c)))]
  congr 1; omega

end Mosaic

#print axioms Mosaic.cost_base
#print axioms Mosaic.cost_shift
#print axioms Mosaic.cost_cap
#print axioms Mosaic.allocate
end Bounds86
