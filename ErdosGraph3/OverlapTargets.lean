import ErdosGraph3.OverlapDichotomy

/-!
# Erdős 567(iii), a logarithmic improvement with linear edge budget

Take any integer k ≥ 32. The factor is 1152 k (1 + log k). There is a
linear bound for targets with degeneracy O((m log m)^(2/5)) and maximum
degree O(m^(3/5 - 22/(5k))). A more general version uses an elimination
order with O(m^(1-4/k)) length-two walks at each step. These are partial
results and the unrestricted problem remains outside these hypotheses.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} [Fintype V] [Fintype W]
  {N d k : ℕ} {p r K L : ℝ}

theorem erdos_567_h5_order (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 9216 * #H.edgeFinset ≤ N) (hk : 32 ≤ k)
    (low : Degenerate H univ d)
    (lim : factor k ^ 2 * (d:ℝ)^5 ≤ ((N:ℝ) * log N)^2)
    (kn : 0 ≤ K) (walk : WalkBound N K k d) (thin : LightOrder H univ d K) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  rcases reserve_dichotomy hk (by exact_mod_cast pos) kn lim walk with sm | ⟨_,_,scale⟩
  · exact erdos_567_h5 G H eq pos active (by omega) low (by exact_mod_cast sm)
  exact erdos_567_h5_visits G H eq active edges scale low thin

theorem erdos_567_h5_walks (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 9216 * #H.edgeFinset ≤ N) (hk : 32 ≤ k)
    (low : Degenerate H univ d)
    (lim : factor k ^ 2 * (d:ℝ)^5 ≤ ((N:ℝ) * log N)^2)
    (kn : 0 ≤ K) (cap : K^k ≤ (N:ℝ)^(k-4)) (thin : LightOrder H univ d K) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply erdos_567_h5_order G H eq pos active edges hk low lim kn _ thin
  intro p r _ rp size _ _
  exact reserve_visits hk rp size cap

theorem erdos_567_h5_max (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 9216 * #H.edgeFinset ≤ N) (hk : 32 ≤ k)
    (low : Degenerate H univ d)
    (lim : factor k ^ 2 * (d:ℝ)^5 ≤ ((N:ℝ) * log N)^2)
    (ln : 0 ≤ L) (cap : L^(5*k) ≤ (N:ℝ)^(3*k-22)) (degree : ∀ x, (deg H univ x:ℝ) ≤ L) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply erdos_567_h5_order G H eq pos active edges hk low lim
    (mul_nonneg (Nat.cast_nonneg d) ln) _ ((few_of_degree ln (fun x _ => degree x) d).order low)
  intro p r pp rp size deg pt
  exact reserve_degree (by exact_mod_cast pos) rp ln deg pp pt (reserve_max hk rp size cap)

#print axioms erdos_567_h5_order
#print axioms erdos_567_h5_walks
#print axioms erdos_567_h5_max
end Bounds567.Packing
