import ErdosGraph3.ClippedHost
import ErdosGraph3.ClippedChoiceScale

/-!
# Erdős 567(iii), a three-fifths power of the logarithm

Let H have m edges, no isolates and degeneracy at most d. If N ≥ 36m
is positive and 2097152³ d⁵ ≤ N² (log N)³, then H₅ appears in red or
H in blue. There is no maximum-degree condition on H. This extends
the logarithmic range at linear order but leaves arbitrary d open.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V} {N D d : ℕ} {r : ℝ}

lemma thick [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (edges : 36*#H.edgeFinset ≤ N) (low : Degenerate H univ d)
    {x : V} (lx : load G x ≤ 4*N) (num : deg G S x = D) (dp : 0 < D)
    (big : 108*d^2*N ≤ D^3) : Fits H G (core H N D) S := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (eq.symm ▸ pos)
  obtain ⟨B,sub,sz,k,c,g⟩ := second_prune eq lx (near G S x)
    (fun _ hy => (mem_near.mp hy).2) num dp
  have lim : 3*d*k ≤ D := by
    have b : (3*d*k)^2 ≤ D^2 := by
      apply le_of_mul_le_mul_left _ dp
      linarith only [big,Nat.mul_le_mul_left (d^2) c]
    nlinarith only [b]
  have t := core_size H pos edges D
  exact (greedy (low.restrict (subset_univ (core H N D))) g (by linarith only [t,lim,sz])).mono
    (sub.trans near_subset)

theorem Scale.apply (s : Scale N r d) (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 36*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  let _ : Nonempty V := Fintype.card_pos_iff.mp (eq.symm ▸ pos)
  have sz := size_no_isolates H active
  have order : 6*Fintype.card W ≤ N := by omega
  obtain ⟨S,half,loads,x,hx,red⟩ := first_set eq pos no
  let D := deg G S x
  by_cases easy : 3*d*D ≤ N
  · have room : #(@univ W _) + d*D ≤ #S := by rw [card_univ]; linarith
    exact (greedy low red room).copy
  have dp : 0 < D := Nat.pos_of_ne_zero fun e => easy (by simp [e])
  apply core_extend half order red
  rcases le_total (2048*(d:ℝ)*D) ((N:ℝ)*log r) with sparse|dense
  · exact s.thin eq pos edges low half dp loads red sparse
  · exact thick eq pos edges low (loads x hx) rfl dp (by exact_mod_cast s.dense dense)

theorem erdos_567_h5_entropy (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 36*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d)
    (lim : 2097152^3*(d:ℝ)^5 ≤ (N:ℝ)^2*(log N)^3) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  rcases find_scale (by exact_mod_cast pos) lim with sm | ⟨r,s⟩
  · exact erdos_567_h5 G H eq pos active edges low (by exact_mod_cast sm)
  exact s.apply G H eq pos active edges low

#print axioms thick
#print axioms Scale.apply
#print axioms erdos_567_h5_entropy
end Bounds567.Packing.Clipped
