import ErdosGraph3.RareDualParameters

/-!
# Packing a target with a small exceptional subgraph

The exceptional set can be chosen freely, subject to its order
and degeneracy. The remainder needs a deletion order with bounded
numbers of two-step walks. In particular, selecting the vertices
of degree greater than √N works with no extra order hypothesis.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d e : ℕ}
  {X r p L q β u γ : ℝ}

lemma SplitOrder.raise {z : ℕ} (s : SplitOrder H T L d e)
    (low : Degenerate H T d) (h : min d e ≤ z) : SplitOrder H T L d z := by
  obtain ⟨R,sub,sz,tiny,rest⟩ := s
  refine ⟨R,sub,sz,?_,rest⟩
  intro B part ne
  rcases le_total d e with v|v
  · obtain ⟨x,hx,deg⟩ := low B (part.trans sub) ne
    rw [min_eq_left v] at h
    exact ⟨x,hx,deg.trans h⟩
  obtain ⟨x,hx,deg⟩ := tiny B part ne
  rw [min_eq_right v] at h
  exact ⟨x,hx,deg.trans h⟩

lemma Phase.root (h : Phase X r q β d) : √X = r^64 := by
  have a := pow_pos h.rp 64
  rw [h.size,show (128:ℕ) = 64*2 from rfl,pow_mul,sqrt_sq a.le]

variable [Fintype V] [Fintype W]

theorem erdos_567_h5_split (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d) (split : SplitOrder H univ (√N) d e)
    (cap : (2:ℝ)^100*(d:ℝ)^5 ≤ (N:ℝ)^2*(log N)^5)
    (mix : (2:ℝ)^240*(d:ℝ)^10*(e:ℝ)^5 ≤ (N:ℝ)^6*(log N)^11) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  rcases find_dual (by exact_mod_cast pos) cap mix with sm|⟨r,q,β,u,γ,z,a,h,k,c⟩
  · exact erdos_567_h5 G H eq pos active (by omega) low (by exact_mod_cast sm)
  rw [h.root] at split
  exact h.apply_split k c G H eq pos active edges low (split.raise low a)

theorem erdos_567_h5_mixed (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d) (tiny : Degenerate H (exceptional H univ (√N)) e)
    (cap : (2:ℝ)^100*(d:ℝ)^5 ≤ (N:ℝ)^2*(log N)^5)
    (mix : (2:ℝ)^240*(d:ℝ)^10*(e:ℝ)^5 ≤ (N:ℝ)^6*(log N)^11) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  rcases find_dual (by exact_mod_cast pos) cap mix with sm|⟨r,q,β,u,γ,z,a,h,k,c⟩
  · exact erdos_567_h5 G H eq pos active (by omega) low (by exact_mod_cast sm)
  rw [h.root] at tiny
  exact h.apply_split k c G H eq pos active edges low
    ((h.split (by omega) low tiny).raise low a)

#print axioms SplitOrder.raise
#print axioms Phase.root
#print axioms erdos_567_h5_split
#print axioms erdos_567_h5_mixed
end Bounds567.Packing.Rare
