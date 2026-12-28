import ErdosGraph3.CubeTrim
import ErdosGraph3.CubeStability

/-!
# A density inequality for XORs of arbitrary pattern tests

The reference rule g can have any admissible high coefficient
layers. The target f may differ from g plus the XOR of a formula.
The three error terms measure individual bit disagreements, masks
with many free indices, and full squares. Each is averaged at its
own support size.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} {d k : ℕ}

theorem Scales.left {w : Finset V → ℝ} (h : Scales k w) (p : ℝ) :
    Scales k (fun J => p * w J) := by
  intro J
  rw [← mul_sum,h J,mul_left_comm]

variable [Fintype V]

theorem err_triangle (f g r : Rules V) (i : V) : err f r i ≤ err f g i + err g r i := by
  unfold err
  rw [← (uniform V).add]
  apply (uniform V).mono
  intro x
  by_cases t : f i x = g i x
  · rw [t]
    exact le_add_of_nonneg_left (ind_nn _)
  · exact (ind_le _).trans ((show (1 : ℝ) = ind (f i x ≠ g i x) by simp [ind,t]).trans_le
      (le_add_of_nonneg_right (ind_nn _)))

variable [LinearOrder V] {m N : ℕ} {f g : Rules V}

namespace Formula
variable (T : Formula V)

theorem local_charge (f : Rules V) (pn : 0 < N) {J : Finset V}
    (a : Fits d J g) (l : N * limit d N ≤ J.card) :
    (N : ℝ) * (∑ i ∈ J, bias f i) ≤ 8 * J.card +
      penalty N J.card * ((∑ i ∈ J, err f (g + T.rule) i) + T.load (d+1) J +
        pairs (sqRate f) J) := by
  have e := face_stability pn (a.add (T.trim_fits d J)) l f
  refine e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add ?_ le_rfl) (penalty_nn N J.card)))
  have t := sum_le_sum (s := J) (fun i _ => err_triangle f (g + T.rule)
    (g + (T.trim d J).rule) i)
  rw [sum_add_distrib] at t
  exact t.trans (add_le_add le_rfl (T.trim_cost d J g))

theorem global_charge (f : Rules V) (pn : 0 < N) (t : d+1 < m)
    (l : N * limit d N ≤ m) (u : m ≤ Fintype.card V)
    (a : ∀ J : Finset V, J.card = m → Fits d J g) :
    (N : ℝ) * (∑ i, bias f i) - 8 * Fintype.card V -
      penalty N m * (∑ i, err f (g + T.rule) i) ≤
    penalty N m * (adjusted (d+1) m (T.load (d+1)) univ +
      adjusted 1 m (pairs (sqRate f)) univ) := by
  let b (i : V) := (N : ℝ) * bias f i - 8 - penalty N m * err f (g + T.rule) i
  have e (J : Finset V) : (∑ i ∈ J, b i) =
      (N : ℝ) * (∑ i ∈ J, bias f i) - 8 * J.card -
      penalty N m * (∑ i ∈ J, err f (g + T.rule) i) := by
    simp only [b,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    ring
  have q := (scales_pairs (sqRate_self f)).left (penalty N m)
  have p := (T.load_scales (d+1)).left (penalty N m)
  have step (J : Finset V) (_ : J ⊆ univ) (v : J.card = m) :
      (∑ i ∈ J, b i) ≤ penalty N m * T.load (d+1) J + penalty N m * pairs (sqRate f) J := by
    have r := T.local_charge f pn (a J v) (l.trans_eq v.symm)
    rw [e,v]
    rw [v] at r
    linarith only [r]
  have z := two_statistics b p q t (by omega) (u.trans_eq card_univ.symm) step
  rw [e,card_univ] at z
  apply z.trans_eq
  unfold adjusted
  ring

end Formula

#print axioms Formula.local_charge
#print axioms Formula.global_charge
end Bounds86
