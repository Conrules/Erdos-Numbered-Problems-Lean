import ErdosGraph3.BridgeRoute

/-!
# Packing the entire core

Apply the dichotomy on the set of vertices above half the red degree
threshold. If the uniform codegree estimate fails, its witness gives
both enough space for the exceptional part and a large enough local host.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}
variable [Fintype V] [Fintype W] {q p r L k : ℝ}

theorem Route.either [DecidableRel H.Adj] (a : Route N q p r L k d)
    (eq : Fintype.card V = N) (pos : 0 < N) (no : ¬ H5 ⊑ G)
    (edges : 36864 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (far : N < 3*d*F) (red : ∀ x ∈ S, deg G S x ≤ F)
    (sub : B ⊆ S) (many : q*F ≤ #B) (centres : ∀ x ∈ B, F ≤ 2*deg G S x)
    (loads : ∀ x ∈ S, load G x ≤ 8*N) :
    Fits H G (core H N F) S := by
  by_cases cap : ∀ v ∈ B, ∀ z ∈ B, z ≠ v → (deg G (near G B v) z:ℝ) ≤ k
  · exact a.low_pair eq pos edges low far red sub many cap
  push Not at cap
  obtain ⟨v,hv,z,_,ne,lg⟩ := cap
  let I := near G (near G B v) z
  change k < (#I:ℝ) at lg
  have i : I ⊆ near G S v := near_subset.trans (near_mono G sub v)
  have zi : ∀ y ∈ I, G.Adj z y := fun _ hy => (mem_near.mp hy).2
  apply high_pair eq pos no edges low a.inner a.wide a.lp far (centres v hv)
    (loads v (sub hv)) ne i zi
  · have e : 12*(N:ℝ) < (#I:ℝ)^2 := lt_of_le_of_lt a.cap (by nlinarith [a.kp])
    exact_mod_cast e
  have h : 4*(#H.edgeFinset:ℝ) ≤ N := by
    exact_mod_cast (show 4 * #H.edgeFinset ≤ N by omega)
  exact h.trans (a.vol.trans (mul_le_mul_of_nonneg_right lg.le a.lp.le))

lemma large_greedy [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N)
    (edges : 36864 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (lx : load G x ≤ 8*N) (num : deg G S x = D) (posD : 0 < D)
    (big : 216*d^2*N ≤ D^3) : Fits H G (core H N D) S := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (eq.symm ▸ pos)
  obtain ⟨B,sub,sz,k,c,g⟩ := local_cut eq lx (near G S x)
    (fun _ hy => (mem_near.mp hy).2) num posD
  have lim : 3*d*k ≤ D := by
    have b : (3*d*k)^2 ≤ D^2 := by
      apply le_of_mul_le_mul_left _ posD
      linarith only [big,Nat.mul_le_mul_left (d^2) c]
    nlinarith only [b]
  have t := small_core H pos edges D
  exact (greedy (low.restrict (subset_univ (core H N D))) g (by linarith only [t,lim,sz])).mono
    (sub.trans near_subset)

#print axioms Route.either
#print axioms large_greedy
end Bounds567.Packing
