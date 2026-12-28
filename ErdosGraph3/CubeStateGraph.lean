import ErdosGraph3.CubeStateTotal
import ErdosGraph3.CubeRobust

/-!
# Graph version of the stability estimate for additive states

A reference graph K is allowed some unstable inputs in its output
rule. H may differ from K on a separate budget of edges. Large
enough excess density in H forces many full squares in H.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph

variable {M : Type*} [AddCommMonoid M] {D : Gauge M}
  {k n N B m : ℕ} {ε ρ r γ : ℝ} {H K : Graph n}

def Gauge.Regular (D : Gauge M) (k : ℕ) (ρ γ : ℝ) (K : Graph n) :=
  ∃ (a : ArrayOf (Fin n) M) (bad : ArrayOf (Fin n) Prop),
    D.Layer k 0 univ a ∧ D.Stable ρ univ a (edgeRule K) bad ∧
    (∑ i, risk bad i) ≤ γ * n

theorem graph_bias (hn : 0 < n) (h : H ≤ cube n)
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    2 * ε * n ≤ (∑ i, bias (edgeRule H) i) := by
  have v := edge_identity h
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2^n by positivity)).mp
  have e : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [e] at v ⊢
  linarith only [b,v]

theorem Gauge.Bound.graph (e : D.Bound ρ N B k m r)
    (hr : 0 ≤ r) (pb : 0 < penalty N B) (pm : 2 ≤ m) (u : m ≤ n)
    (h : H ≤ cube n) (g : K ≤ cube n) (z : D.Regular k ρ (penalty N B)⁻¹ K)
    (p : 11 + (k : ℝ) ≤ (N : ℝ) * (2 * ε))
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (c : penalty N m * edits H K ≤ (n : ℝ) * 2^(n-1)) :
    8 * (squareCount (cube n) : ℝ) ≤
      (m - (1 : ℝ)) * penalty N m * squareCount H := by
  have hn : 0 < n := by omega
  have card : (univ : Finset (Fin n)).card = n := by simp
  obtain ⟨a,bad,t,s,q⟩ := z
  have ev : (11 + (k : ℝ)) * n ≤ (N : ℝ) * (∑ i, bias (edgeRule H) i) := by
    refine (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (graph_bias hn h b) (Nat.cast_nonneg _)
  have safe : penalty N B * (∑ i, risk bad i) ≤ n := by
    refine (mul_le_mul_of_nonneg_left q pb.le).trans_eq ?_
    rw [← mul_assoc,mul_inv_cancel₀ pb.ne',one_mul]
  have x := e.squares pm (u.trans_eq card.symm) (edgeRule H) (edge_blind K)
    (fun J v _ => s.local_of_exact t v hr)
    (by rw [card]; exact ev) (by rw [card]; exact safe)
    (by rw [card]; exact small_edits hn h g c)
  rw [card] at x
  rw [all_squares,← square_identity,mul_left_comm _ ((2 : ℝ)^n),mul_assoc ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left x (by positivity)

#print axioms graph_bias
#print axioms Gauge.Bound.graph
end Bounds86
