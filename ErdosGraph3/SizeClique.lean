import ErdosGraph3.SizeProfile
import ErdosGraph3.SizeScale

/-!
# A logarithmic improvement for H₅ versus a clique

The two degrees are linked by a square moment. Applying a local occupancy
inequality twice gives R(H₅,K_{k+1}) = O((k/log k)^(5/2)). Compare the
O(k^(5/2)) observation in §6 of https://arxiv.org/abs/2202.10388.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

open Real

lemma clique_bound {n d l k t y : ℝ} (ht : 1 ≤ t) (hn : 0 ≤ n)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hk : 1 ≤ k) (hy : 1 ≤ y) (small : y ≤ t)
    (prod : y*k ≤ t^3) (lim : k ≤ (1 + log y) * t^2)
    (first : (1 + log y)*n ≤ 2*k * (y * (2 + k) + 2*d))
    (moment : d*l^2 ≤ 12*n) (second : (1 + log y)*d ≤ 2*k*(3*y + 2*l)) :
    n ≤ 160*t^5 := by
  have yp : 0 < y := by linarith
  apply couple ht hn hd _ _ moment
  · have a := scaled_order hy lim (by positivity) first
    have g : y ≤ y*k := le_mul_of_one_le_right yp.le hk
    have q : y * (2+k) ≤ 3*t^3 := by linarith
    linarith only [a,mul_le_mul_of_nonneg_left q (sq_nonneg t)]
  · have b := scaled_order hy lim (by positivity) second
    linarith only [b,mul_le_mul_of_nonneg_left small (sq_nonneg t)]

lemma scale_root {k : ℝ} (hk : 1 ≤ k) :
    1 ≤ √(4*k / (1 + log k)) ∧ 4*k ≤ (1 + log k) * (√(4*k / (1 + log k)))^2 := by
  have p : 0 < k := by linarith
  have q : 0 < 1 + log k := by linarith [log_nonneg hk]
  have r : 1 ≤ 4*k / (1 + log k) := by
    rw [le_div_iff₀ q]
    linarith [log_le_sub_one_of_pos p]
  constructor
  · simpa using Real.sqrt_le_sqrt r
  · rw [Real.sq_sqrt (by linarith : 0 ≤ 4*k / (1 + log k)),mul_div_cancel₀ _ q.ne']

variable {V : Type} [Fintype V] {k : ℕ}

theorem erdos_567_h5_clique (G : SimpleGraph V) (hk : 2 ≤ k)
    (size : 160 * (√(4*(k:ℝ) / (1 + log k)))^5 < Fintype.card V) :
    H5 ⊑ G ∨ (⊤ : SimpleGraph (Fin (k+1))) ⊑ Gᶜ := by
  by_contra bad
  obtain ⟨no,blue⟩ := not_or.mp bad
  have kp : (1:ℝ) ≤ k := by exact_mod_cast show 1 ≤ k by omega
  obtain ⟨ht,limit⟩ := scale_root kp
  obtain ⟨y,hy,small,prod,lim⟩ := scale_test ht kp limit
  have np : 0 < Fintype.card V := by
    have : 0 < (Fintype.card V : ℝ) := lt_of_le_of_lt (by positivity) size
    exact_mod_cast this
  obtain ⟨S,sz,x,_,low,red⟩ := first_prune rfl np no
  obtain ⟨a,l,hl,c,b⟩ := profile rfl no sz low rfl red hk (cap_of_no_clique blue) hy
  exact size.not_ge (clique_bound ht (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hl kp hy small prod lim a c b)

#print axioms clique_bound
#print axioms erdos_567_h5_clique
end Bounds567
