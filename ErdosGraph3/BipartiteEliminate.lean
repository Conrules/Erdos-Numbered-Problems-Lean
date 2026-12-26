import ErdosGraph3.BipartiteResidual
import Mathlib.Analysis.Matrix.PosDef

/-!
# Elimination of the residual matrix

For a negative eigenvalue u of E and associated eigenvector v,
both v and Av vanish on the full-degree class. Each vertex has
at most t neighbours outside that class. The sup norm of A^2 v
is therefore at most t^2 times the sup norm of v. But A^2 v =
(tm+1-u)v. When t^2 <= tm+1 this excludes u < 0. The matrix E
is then positive semidefinite with zero trace, hence zero.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

theorem hermitian (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) :
    (rem G m t).IsHermitian := by
  ext x y
  simp [Matrix.conjTranspose_apply,rem_swap G m t y x]

theorem Frame.row_norm (h : Frame G m t b H) {v : V → ℝ} {r : ℝ}
    (a : ∀ x ∈ H, v x = 0) (p : 0 ≤ r) (c : ∀ x, |v x| ≤ r) (x : V) :
    |(adj G *ᵥ v) x| ≤ (t:ℝ) * r := by
  have f (y : V) (_ : y ∈ G.neighborFinset x) : |v y| ≤ (drop G m t y:ℝ) * r := by
    rw [h.drop_eq]
    by_cases u : y ∈ H
    · simp [u,a y u]
    · simpa [u] using c y
  have z : (∑ y ∈ G.neighborFinset x, drop G m t y) ≤ t := by
    have d : ∑ y ∈ G.neighborFinset x, drop G m t y = hit G Hᶜ x := by
      simp_rw [h.drop_eq,mark_count]
    rw [d]
    have := h.equitable x
    omega
  rw [adj,G.adjMatrix_mulVec_apply]
  apply (abs_sum_le_sum_abs v _).trans
  refine (sum_le_sum f).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast z) p

theorem Frame.nonnegative (h : Frame G m t b H) (big : t^2 ≤ t*m+1)
    {v : V → ℝ} {u : ℝ} (nv : v ≠ 0) (e : rem G m t *ᵥ v = u • v) :
    0 ≤ u := by
  by_contra! neg
  let w := rem G m t *ᵥ v
  have nw : w ≠ 0 := by unfold w; rw [e]; exact smul_ne_zero neg.ne nv
  have van (f : V → ℝ) (x : V) (hx : x ∈ H) : (rem G m t *ᵥ f) x = 0 := by
    simp [Matrix.mulVec,dotProduct,h.support hx]
  have van' (x : V) (hx : x ∈ H) : (adj G *ᵥ w) x = 0 := by
    unfold w
    rw [mulVec_mulVec,h.comm,← mulVec_mulVec]
    exact van _ x hx
  have a : rem G m t *ᵥ w = u • w := by
    change rem G m t *ᵥ (rem G m t *ᵥ v) = _
    rw [e,mulVec_smul]
  have r := congrArg (fun M : Matrix V V ℝ => M *ᵥ v) h.identity
  change (_ + _) *ᵥ v = (_ • rem G m t) *ᵥ v at r
  rw [add_mulVec,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec v (rem G m t)] at r
  have eq : adj G *ᵥ (adj G *ᵥ w) = (((t*m+1:ℕ):ℝ)-u) • w := by
    rw [sub_smul,mulVec_mulVec,eq_sub_iff_add_eq,← a]
    exact r
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nw
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |w i|) ⟨j,mem_univ _⟩
  have p : 0 < |w i| := (abs_pos.mpr nj).trans_le (hi j (mem_univ _))
  have c := h.row_norm (van v) p.le fun x => hi x (mem_univ _)
  have d := h.row_norm van' (mul_nonneg (Nat.cast_nonneg _) p.le) c i
  rw [eq,Pi.smul_apply,smul_eq_mul,abs_mul] at d
  have f : (t:ℝ)^2 ≤ ((t*m+1:ℕ):ℝ) := by exact_mod_cast big
  have g : (t:ℝ)^2 < ((t*m+1:ℕ):ℝ)-u := by linarith
  have z := mul_lt_mul_of_pos_right (g.trans_le (le_abs_self _)) p
  rw [sq,mul_assoc] at z
  exact z.not_ge d

theorem Frame.eliminate (h : Frame G m t b H) (big : t^2 ≤ t*m+1) : rem G m t = 0 := by
  have s := hermitian G m t
  have p : (rem G m t).PosSemidef := by
    apply s.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    exact h.nonnegative big ((WithLp.ofLp_eq_zero 2).ne.2
      (s.eigenvectorBasis.orthonormal.ne_zero i)) (s.mulVec_eigenvectorBasis i)
  exact p.trace_eq_zero_iff.mp (by simp [Matrix.trace,h.zero_diag])

#print axioms Frame.eliminate
end Bounds558.Extremal
