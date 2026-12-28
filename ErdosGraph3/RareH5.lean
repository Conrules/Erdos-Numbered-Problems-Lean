import ErdosGraph3.RarePartition

/-!
# Erdős 567(iii), a logarithmic exponent of 11/15

For a target of degeneracy at most d with no isolated vertices it suffices
that N ≥ 73728 m and 2^240 d^15 ≤ N^6 (log N)^11. No restriction on the
maximum degree or the chromatic number is needed. The general question
for higher degeneracy remains open.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

variable [Fintype W]

theorem Phase.apply (h : Phase N r q β d) (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨A,sz,loads,x,hx,red,alt⟩ := partition eq pos no h.bp
  have large : 8 ≤ N := by
    have v : (8:ℝ) ≤ N := by linarith only [h.upper_order,one_le_pow₀ h.one (n := 120)]
    exact_mod_cast v
  have vp : 0 < N/4 := by omega
  have count := size_no_isolates H active
  apply core_extend (by omega : N/4 ≤ 2*#A) (by omega : 6 * Fintype.card W ≤ N/4) red
  apply h.fit eq pos no loads (by omega) (low.restrict (subset_univ _)) sz hx red alt
  have e : 18432*#H.edgeFinset ≤ N/4 := by omega
  apply le_of_mul_le_mul_right _ vp
  linarith only [core_volume H (N/4) (deg G A x),Nat.mul_le_mul_left (deg G A x) e]

theorem erdos_567_h5_rare (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d)
    (lim : (2:ℝ)^240*(d:ℝ)^15 ≤ (N:ℝ)^6*(log N)^11) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  rcases find_phase (by exact_mod_cast pos) lim with sm|⟨r,q,β,h⟩
  · exact erdos_567_h5 G H eq pos active (by omega) low (by exact_mod_cast sm)
  exact h.apply G H eq pos active edges low

#print axioms Phase.apply
#print axioms erdos_567_h5_rare
end Bounds567.Packing.Rare
