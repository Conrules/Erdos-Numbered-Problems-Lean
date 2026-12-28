import ErdosGraph3.SizeCap
import ErdosGraph3.SizeProduct

/-!
# Erdős 567(iii) for arbitrary targets with a logarithmic saving

For H with m positive edges and no isolates we obtain the sufficient
threshold 240 (9m/(1 + log m))^(5/4) for a red H₅ or a blue H. Natural
logarithms are used throughout. The parameterized version permits isolates.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

open Real

variable {V : Type} {W : Type*} [Fintype V] [Fintype W]
  {N : ℕ} {y : ℝ}

theorem erdos_567_h5_parameter (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (order : 6 * Fintype.card W ≤ N)
    (hy : 1 ≤ y) (size : 240*y^10 ≤ N)
    (cost : (#H.edgeFinset : ℝ) ≤ y^8*(1 + log y)) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  have p : 0 < y := by linarith
  have np : (0:ℝ) < N := lt_of_lt_of_le (by positivity) size
  have pos : 0 < N := by exact_mod_cast np
  by_contra bad
  obtain ⟨no,miss⟩ := not_or.mp bad
  obtain ⟨S,sz,x,_,low,red⟩ := first_prune eq pos no
  obtain ⟨k,hk,cap,vol⟩ := cap_of_missing pos sz order red miss
  obtain ⟨a,l,hl,c,s⟩ := profile eq no sz low rfl red hk cap hy
  have r : (k:ℝ)*N ≤ 6*(deg G S x : ℝ) * #H.edgeFinset := by exact_mod_cast vol
  exact product_impossible hy np (Nat.cast_nonneg _) (by exact_mod_cast hk) size
    (budget (Nat.cast_nonneg _) r cost) a hl c s

lemma edge_scale {m : ℝ} (hm : 1 ≤ m) :
    ∃ y : ℝ, 1 ≤ y ∧ m ≤ y^8*(1 + log y) ∧ y^10 = (√(√(9*m/(1 + log m))))^5 := by
  have p : 0 < m := by linarith
  have q : 0 < 1 + log m := by linarith [log_nonneg hm]
  let u := 9*m/(1 + log m)
  have one : 1 ≤ u := by
    unfold u
    rw [le_div_iff₀ q]
    linarith [log_le_sub_one_of_pos p]
  have a : 1 ≤ √u := by simpa using sqrt_le_sqrt one
  have b : 1 ≤ √(√u) := by simpa using sqrt_le_sqrt a
  let y := √(√(√u))
  have hy : 1 ≤ y := by simpa [y] using sqrt_le_sqrt b
  have yp : 0 < y := by linarith
  have e : y^2 = √(√u) := Real.sq_sqrt (by linarith)
  have f : y^8 = u := by
    rw [show 8 = 2*2*2 from rfl,pow_mul,pow_mul,e,
      Real.sq_sqrt (by linarith : 0 ≤ √u),Real.sq_sqrt (by linarith : 0 ≤ u)]
  refine ⟨y,hy,?_,?_⟩
  · have r : y^8 * (1 + log m) = 9*m := by rw [f]; exact div_mul_cancel₀ _ q.ne'
    have t := log_le_sub_one_of_pos (div_pos p (pow_pos yp 8))
    rw [log_div p.ne' (pow_pos yp 8).ne',log_pow] at t
    have h := mul_le_mul_of_nonneg_right t (pow_pos yp 8).le
    rw [sub_mul (m / y^8),div_mul_cancel₀ _ (pow_pos yp 8).ne'] at h
    norm_num at h
    linarith [pow_pos yp 8]
  · rw [show 10 = 2*5 from rfl,pow_mul,e]

theorem erdos_567_h5_log (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (active : ∀ x, ∃ z, H.Adj x z) (nonzero : 0 < #H.edgeFinset)
    (size : 240 * (√(√(9*(#H.edgeFinset:ℝ)/(1 + log #H.edgeFinset))))^5 ≤ Fintype.card V) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  obtain ⟨y,hy,cost,e⟩ := edge_scale (m := #H.edgeFinset)
    (by exact_mod_cast show 1 ≤ #H.edgeFinset from nonzero)
  rw [← e] at size
  apply erdos_567_h5_parameter G H rfl _ hy size cost
  have p : 0 < y := by linarith
  have q := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) (pow_pos p 8).le
  have r : 12*(#H.edgeFinset:ℝ) ≤ Fintype.card V := by
    linarith [pow_le_pow_right₀ hy (by decide : 9 ≤ 10),pow_pos p 10]
  have s : 12 * #H.edgeFinset ≤ Fintype.card V := by exact_mod_cast r
  have v := size_no_isolates H active
  omega

#print axioms erdos_567_h5_parameter
#print axioms erdos_567_h5_log
end Bounds567
