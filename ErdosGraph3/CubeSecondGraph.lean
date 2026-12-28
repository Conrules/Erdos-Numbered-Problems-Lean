import ErdosGraph3.CubeSecondFace
import ErdosGraph3.CubeUniform

/-!
# A graph inequality with a quadratic edit scale

The reference does not have to be square-free. The graph whose
squares are counted does not have to use a state rule. The
quantity 2ε - 2θ - (2/θ - 2)δ pays for the density losses in the
conditional pressure argument.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {M : Type*} [AddCommMonoid M] {D : Gauge M} {k n N B m : ℕ}
  {ε θ ρ r δ : ℝ} {H K : Graph n}

theorem Gauge.Second.graph (e : D.Second θ ρ N B k m r) (ha : 0 < θ) (hb : 2*θ ≤ 1)
    (hr : 0 ≤ r) (pb : 0 < penalty N B) (pm : 2 ≤ m) (u : m ≤ n)
    (h : H ≤ cube n) (g : K ≤ cube n) (z : D.Regular k ρ (penalty N B)⁻¹ K)
    (p : (11 : ℝ) ≤ (N : ℝ) * (2*ε - 2*θ - (2/θ-2)*δ))
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (c : (edits H K : ℝ) ≤ δ * n * 2^(n-1)) :
    8 * (squareCount (cube n) : ℝ) ≤
      (m - (1 : ℝ)) * penalty N m * squareCount H := by
  have hn : 0 < n := by omega
  have card : (univ : Finset (Fin n)).card = n := by simp
  obtain ⟨a,bad,t,s,q⟩ := z
  have safe : penalty N B * (∑ i, risk bad i) ≤ n := by
    refine (mul_le_mul_of_nonneg_left q pb.le).trans_eq ?_
    rw [← mul_assoc,mul_inv_cancel₀ pb.ne',one_mul]
  have x := e.total ha hb pm (u.trans_eq card.symm) (edge_blind H) (edge_blind K)
    (fun J v _ => s.local_of_exact t v hr)
  rw [card] at x
  have w : (n : ℝ) * (n - (1 : ℝ)) ≤
      (m - (1 : ℝ)) * penalty N m * pairs (sqRate (edgeRule H)) univ := by
    rw [mul_comm (n : ℝ)]
    refine le_trans ?_ x
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast hn))
    have y := mul_le_mul_of_nonneg_left (edit_sum hn h g c) (price_nn ha hb N)
    unfold price at y ⊢
    have nn := Nat.cast_nonneg (α := ℝ) n
    linarith only [safe,y,mul_le_mul_of_nonneg_left (graph_bias hn h b) (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_right (allowance_le k) nn,mul_le_mul_of_nonneg_right p nn]
  rw [all_squares,← square_identity,mul_left_comm _ ((2 : ℝ)^n),mul_assoc ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left w (by positivity)

theorem choose_scale (ht : 0 < θ) (h : θ + (1/θ - 1)*δ < ε) :
    ∃ N : ℕ, 0 < N ∧ 1 ≤ (N : ℝ)*θ ∧ 11 ≤ (N : ℝ)*(2*ε-2*θ-(2/θ-2)*δ) := by
  have a : 0 < 2*ε-2*θ-(2/θ-2)*δ := by
    rw [show (2 : ℝ)/θ = 2*(1/θ) by ring]
    linarith
  obtain ⟨N,e⟩ := exists_nat_gt (max (1/θ) (11/(2*ε-2*θ-(2/θ-2)*δ)))
  obtain ⟨l,r⟩ := max_lt_iff.mp e
  have u : 0 < (N : ℝ) := lt_trans (by positivity) l
  exact ⟨N,by exact_mod_cast u,((div_lt_iff₀ ht).mp l).le,((div_lt_iff₀ a).mp r).le⟩

#print axioms Gauge.Second.graph
#print axioms choose_scale
end Bounds86
