import ErdosGraph3.RareIterChoice

/-!
# An iterated logarithm for H₅ versus a general target

For any target of degeneracy d one may take e=d. Smaller
values of e are allowed if they suffice on the exceptional set.
The coefficient and order conditions are explicit.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d e : ℕ}
  {X r p L q β u γ : ℝ}

variable [Fintype V] [Fintype W]

theorem iter_target (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d)
    (sep : ∀ {r q β}, Phase N r q β d → SplitOrder H univ (r^64) d e)
    (cap : (2:ℝ)^100*(d:ℝ)^5 ≤ (N:ℝ)^2*(log N)^5)
    (mix : (2:ℝ)^256*(d:ℝ)^10*(e:ℝ)^5 ≤ (N:ℝ)^6*(log N)^11*(gain N)^4) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  by_cases sm : 2916*(d:ℝ)^5 ≤ (N:ℝ)^2
  · exact erdos_567_h5 G H eq pos active (by omega) low (by exact_mod_cast sm)
  obtain ⟨r,q,β,u,γ,z,a,h,k,big,c⟩ := choose_iter (by exact_mod_cast pos) cap mix sm
  have split := (sep h).raise low a
  rcases c with c|c
  · exact h.apply_split k c G H eq pos active edges low split
  exact h.iter_apply k big c eq pos active edges low split

theorem erdos_567_h5_iter_split (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d)
    (sep : SplitOrder H univ (√N) d e)
    (cap : (2:ℝ)^100*(d:ℝ)^5 ≤ (N:ℝ)^2*(log N)^5)
    (mix : (2:ℝ)^256*(d:ℝ)^10*(e:ℝ)^5 ≤ (N:ℝ)^6*(log N)^11*(gain N)^4) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  refine iter_target G H eq pos active edges low ?_ cap mix
  intro r q β h
  rwa [← h.root]

theorem erdos_567_h5_iter_mixed (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d)
    (tiny : Degenerate H (exceptional H univ (√N)) e)
    (cap : (2:ℝ)^100*(d:ℝ)^5 ≤ (N:ℝ)^2*(log N)^5)
    (mix : (2:ℝ)^256*(d:ℝ)^10*(e:ℝ)^5 ≤ (N:ℝ)^6*(log N)^11*(gain N)^4) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  refine iter_target G H eq pos active edges low ?_ cap mix
  intro r q β h
  exact h.split (by omega) low (by rwa [← h.root])

#print axioms iter_target
#print axioms erdos_567_h5_iter_split
#print axioms erdos_567_h5_iter_mixed
end Bounds567.Packing.Rare
