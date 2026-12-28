import ErdosGraph3.CubeLost
import ErdosGraph3.CubePack

/-!
# A second moment bound for the sum of the pressures

Write P for the sum of the expected normalized pressures over a
packing of m blocks and D for the sum of the deletion rates at
their pivots. Then P² ≤ m(1+D). The additive one is the entire
cost of the diagonal.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V W : Type*} [Fintype V]

theorem mean_square_sum (T : Finset W) (u : W → Finset V → ℝ) :
    (∑ i ∈ T, (uniform V).E (u i))^2 ≤
      ∑ i ∈ T, ∑ j ∈ T, (uniform V).E (fun x => u i x * u j x) := by
  rw [← mean_sum T u]
  refine ((uniform V).sq _).trans_eq ?_
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [mean_sum T (fun i x => ∑ j ∈ T, u i x * u j x)]
  exact sum_congr rfl fun i _ => mean_sum T (fun j x => u i x * u j x)

theorem mean_diagonal (T : Finset W) (u : W → Finset V → ℝ) (d : W → ℝ)
    (p : ∀ i ∈ T, 0 ≤ d i)
    (a : ∀ i ∈ T, ∀ x, 0 ≤ u i x ∧ u i x ≤ 1)
    (b : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      2 * (uniform V).E (fun x => u i x * u j x) ≤ d i + d j) :
    (∑ i ∈ T, (uniform V).E (u i))^2 ≤ (T.card : ℝ) * (1 + ∑ i ∈ T, d i) := by
  have h (i : W) (hi : i ∈ T) (j : W) (hj : j ∈ T) :
      2 * (uniform V).E (fun x => u i x * u j x) ≤
      d i + d j + if i = j then 2 else 0 := by
    by_cases e : i = j
    · subst j
      rw [if_pos rfl]
      have t : (uniform V).E (fun x => u i x * u i x) ≤ 1 :=
        (uniform V).le fun x => (mul_le_of_le_one_left (a i hi x).1
          (a i hi x).2).trans (a i hi x).2
      linarith only [t,p i hi]
    · rw [if_neg e,add_zero]
      exact b i hi j hj e
  have r (i : W) (hi : i ∈ T) :
      2 * (∑ j ∈ T, (uniform V).E (fun x => u i x * u j x)) ≤
      T.card * d i + (∑ j ∈ T, d j) + 2 := by
    rw [mul_sum]
    exact (sum_le_sum (h i hi)).trans_eq (by simp [sum_add_distrib,hi])
  have v := sum_le_sum r
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at v
  linarith only [v,mean_square_sum T u]

variable [LinearOrder V] {I J : Finset V} {T : Finset (Block I)} {N : ℕ} {f g : Rules V}

theorem Packed.moment (t : Packed (N^2) T J) (hp : 0 < N)
    (q : SquareFree I f) (b : Blind I f) (c : Blind I g) (h : SideSymmetric I g) :
    (∑ A ∈ T, (uniform V).E (A.pressure g N))^2 ≤
      (T.card : ℝ) * (1 + ∑ A ∈ T, del f g A.p) := by
  refine mean_diagonal T (fun A => A.pressure g N) (fun A => del f g A.p)
    (fun A _ => (uniform V).nnE (fun _ => ind_nn _))
    (fun A ha x => ⟨A.pressure_nn _ _ _,A.pressure_le g hp (t.left _ ha) x⟩) ?_
  intro A ha B hb ne
  rcases t.ordered A ha B hb ne with s|s
  · exact (mul_le_mul_of_nonneg_left
      (Block.pressure_pair h s hp (t.right _ ha) (t.left _ hb))
      (by norm_num : (0 : ℝ) ≤ 2)).trans (square_del q b c A.pin B.pin)
  · simp only [mul_comm (A.pressure _ _ _),add_comm (del _ _ A.p)]
    exact (mul_le_mul_of_nonneg_left
      (Block.pressure_pair h s hp (t.right _ hb) (t.left _ ha))
      (by norm_num : (0 : ℝ) ≤ 2)).trans (square_del q b c B.pin A.pin)

#print axioms mean_diagonal
#print axioms Packed.moment
end Bounds86
