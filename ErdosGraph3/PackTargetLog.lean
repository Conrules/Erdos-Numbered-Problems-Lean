import ErdosGraph3.PackTargets

/-!
# H₅ against arbitrary targets at the logarithmic scale for cliques

For every graph H with m ≥ 1 edges and no isolates, the sufficient host
order is (2050 √(2m)/(1+log m))^(5/2), rounded up. Thus for this bound
one may use the scale of a clique with the same number of edges. This
still leaves the linear question of Erdős 567(iii) open.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {r m z : ℝ}

lemma log_budget (rp : 0 < r) (mp : 0 < m) (zp : 0 < z) (eq : z^2 = 2*m)
    (size : 2050*z ≤ (1 + log m)*r^16) : 64*z ≤ r^16 * log r := by
  have a : log m ≤ 2*log z := by
    have b := log_le_log mp (show m ≤ z^2 by linarith)
    rw [Real.log_pow] at b
    norm_num at b
    exact b
  have p := pow_pos rp 16
  have f := log_le_sub_one_of_pos (div_pos zp p)
  rw [log_div zp.ne' p.ne',Real.log_pow] at f
  have e := mul_le_mul_of_nonneg_right f p.le
  rw [sub_mul (z / r^16),div_mul_cancel₀ _ p.ne'] at e
  norm_num at e
  linarith only [size,mul_le_mul_of_nonneg_right a p.le,e,p]

lemma edge_budget (one : 1 ≤ r) (zp : 0 < z) (eq : z^2 = 2*m)
    (small : 64*z ≤ r^16 * log r) : m ≤ r^34 ∧ 36*m ≤ r^40 := by
  have rp : 0 < r := by linarith
  have e : 64*z ≤ r^17 := by
    linarith only [small,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos rp)
      (pow_pos rp 16).le,pow_pos rp 16]
  have h := pow_le_pow_left₀ (by positivity) e 2
  have u := pow_le_pow_right₀ one (by decide : 34 ≤ 40)
  constructor <;> linarith only [eq,h,u,pow_pos zp 2]

variable {V : Type} {W : Type*} [Fintype V] [Fintype W] {N : ℕ}

theorem erdos_567_h5_target_log (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (active : ∀ x, ∃ y, H.Adj x y)
    (pos : 0 < #H.edgeFinset)
    (size : (2050 * √(2*(#H.edgeFinset:ℝ)) / (1 + log #H.edgeFinset)) ^ ((5:ℝ)/2) ≤ N) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  let m : ℝ := #H.edgeFinset
  let z : ℝ := √(2*m)
  have me : 1 ≤ m := by unfold m; exact_mod_cast show 1 ≤ #H.edgeFinset from pos
  have mp : 0 < m := by linarith
  have q : 0 < 1 + log m := by linarith [log_nonneg me]
  have zp : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have e : z^2 = 2*m := Real.sq_sqrt (by positivity)
  have a : 0 < 2050*z/(1+log m) := by positivity
  change (2050*z/(1+log m)) ^ ((5:ℝ)/2) ≤ N at size
  have np : 0 < N := by exact_mod_cast (Real.rpow_pos_of_pos a _).trans_le size
  obtain ⟨r,one,hN,hr,_⟩ := root_forty (X := N)
    (by exact_mod_cast show 1 ≤ N from np)
  have b := Real.rpow_le_rpow (Real.rpow_nonneg a.le _) size (by norm_num : (0:ℝ) ≤ 2/5)
  rw [← Real.rpow_mul a.le,show (5:ℝ)/2 * (2/5) = 1 by norm_num,
    Real.rpow_one,hr,div_le_iff₀ q,mul_comm (r^16)] at b
  have small := log_budget (by linarith : 0 < r) mp zp e b
  obtain ⟨v,len⟩ := edge_budget one zp e small
  rw [← hN] at len
  unfold m at len
  have edges : 36 * #H.edgeFinset ≤ N := by exact_mod_cast len
  apply h5_forty G H eq one hN active edges v (sqrt_degeneracy H)
  have up : (Nat.sqrt (2 * #H.edgeFinset) : ℝ) ≤ z := by
    have c : (Nat.sqrt (2 * #H.edgeFinset):ℝ)^2 ≤ 2*m := by
      unfold m
      exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt (2 * #H.edgeFinset)))
    nlinarith
  linarith only [small,up]

#print axioms log_budget
#print axioms edge_budget
#print axioms erdos_567_h5_target_log
end Bounds567.Packing
