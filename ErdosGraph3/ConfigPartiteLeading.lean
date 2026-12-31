import ErdosGraph3.ConfigPartiteBlowup
import ErdosGraph3.ConfigPartiteEquivalence

/-!
# The leading coefficient from the bipartite double cover

Every lower coefficient for the graph problem transfers to the
configuration problem after doubling the order and the number
of edges. Floor division allows all sufficiently large orders.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

open Bounds714
open scoped Topology

lemma graph_cover (p : 0 < q) (n : ℕ) :
    2*exPair (n/2) q ≤ ex n 2 (2*q) (q^2) := by
  have j := blowup (by decide : 0 < 2) p n
  rw [Bounds714.equivalent,Nat.factorial_two,mul_comm] at j
  exact j

lemma choose_scale {b : ℝ} (z : 0 ≤ b) (u : C < (1/2:ℝ)^b) :
    ∃ A : ℝ, 0 < A ∧ A < 1/2 ∧ C < 2*A*A^b := by
  have g : Continuous (fun x : ℝ => 2*x*x^b) :=
    (continuous_const.mul continuous_id).mul (Real.continuous_rpow_const z)
  have v : Tendsto (fun x : ℝ => 2*x*x^b) (𝓝[<] (1/2:ℝ))
      (𝓝 (2*(1/2)*(1/2:ℝ)^b)) := g.continuousWithinAt
  have l : C < 2*(1/2)*(1/2:ℝ)^b := by linarith only [u]
  have i : ∀ᶠ x in 𝓝[<] (1/2:ℝ), 0 < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨x,a,h,m⟩ := (i.and (eventually_mem_nhdsWithin.and
    (v.eventually (lt_mem_nhds l)))).exists
  exact ⟨x,a,h,m⟩

lemma floor_half {A : ℝ} (i : A < 1/2) : ∀ᶠ n : ℕ in atTop, A*n ≤ ↑(n/2:ℕ) := by
  have g : Tendsto (fun n : ℕ => (1-2*A)*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  filter_upwards [g.eventually (eventually_ge_atTop 1)] with n h
  have k : (n:ℝ) ≤ 2*↑(n/2:ℕ)+1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  linarith only [h,k]

theorem leading (p : 0 < q) (w : Sharp q) (u : C < (1/2:ℝ)^((2:ℝ)-1/q)) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^((2:ℝ)-1/q) ≤ (ex n 2 (2*q) (q^2):ℝ) := by
  have z : 0 ≤ (2:ℝ)-1/q := by
    have i : (1:ℝ) ≤ q := by exact_mod_cast p
    linarith [one_div_le_one_div_of_le zero_lt_one i]
  obtain ⟨A,h,i,j⟩ := choose_scale z u
  filter_upwards [floor_half i,(Nat.tendsto_div_const_atTop (by decide : (2:ℕ) ≠ 0)).eventually
    (w i)] with n k b
  have e := Real.rpow_le_rpow (by positivity) k z
  rw [Real.mul_rpow h.le (Nat.cast_nonneg _)] at e
  have d : 2*(exPair (n/2) q:ℝ) ≤ (ex n 2 (2*q) (q^2):ℝ) := by exact_mod_cast graph_cover p n
  linarith only [mul_le_mul_of_nonneg_right j.le (show 0 ≤ (n:ℝ)^((2:ℝ)-1/q) by positivity),
    mul_le_mul_of_nonneg_left e h.le,b,d]

#print axioms graph_cover
#print axioms choose_scale
#print axioms floor_half
#print axioms leading
end Bounds1157.Partite
