import ErdosGraph3.ShadowOneDecompose

/-!
# A finite projection with additive loss only

For every k, reduce to a linear system of any strictly
smaller uniformity s ≥ 2. At most (k−1)n/r edges are lost.
In particular, the asymptotic coefficient for general
r-uniform systems, r ≥ 4, is no larger than the one for
linear triple systems, without a multiplicative loss.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

theorem one [Fintype V] (p : 3 ≤ r) (a : AvoidsK r k H) :
    ∃ E ⊆ H, (#H - #E)*r ≤ Fintype.card V*(k-1) ∧ ∃ T, Shrink E r 1 T := by
  have i := to_sparse p a
  obtain ⟨E,s,w,q⟩ := clean i
  have b := trim_all i s w
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at b q
  exact ⟨E,s,q,b⟩

lemma further {s : ℕ} (i : s < r) (w : Shrink E r 1 T) :
    ∃ U, Shrink E r (r-s) U := by
  have b : ∀ e ∈ E, ∃ f ⊆ T e, #f = s := by
    intro e m
    apply exists_subset_card_eq
    rw [w.size m]
    omega
  let U := fun e => if m : e ∈ E then (b e m).choose else ∅
  have y : ∀ e ∈ E, U e ⊆ T e ∧ #(U e) = s := by
    intro e m
    dsimp only [U]
    rw [dif_pos m]
    exact (b e m).choose_spec
  refine ⟨U,fun e m => (y e m).1.trans (w.sub m),?_,?_⟩
  · intro e m
    rw [(y e m).2]
    omega
  · intro e f m n d
    exact (card_le_card (inter_subset_inter (y e m).1 (y f n).1)).trans (w.small m n d)

theorem reduce [Fintype V] {s : ℕ} (p : 2 ≤ s) (q : s < r) (a : AvoidsK r k H) :
    ∃ J : Finset (Finset V), IsLinear J ∧ AvoidsK s k J ∧
      r * #H ≤ r * #J + (k-1) * Fintype.card V := by
  obtain ⟨E,b,c,T,w⟩ := one (by omega : 3 ≤ r) a
  have u : AvoidsK r k E := ⟨fun e m => a.1 e (b m),fun F m => a.2 F (m.trans b)⟩
  obtain ⟨U,t⟩ := further q w
  have v : r-s+2 ≤ r := by omega
  have l := t.lift v u
  rw [show r-(r-s)=s by omega] at l
  refine ⟨E.image U,t.linear,l,?_⟩
  rw [card_image_of_injOn (t.inj v),mul_comm (k-1)]
  rw [mul_comm,Nat.mul_sub] at c
  omega

theorem triples [Fintype V] (q : 4 ≤ r) (a : AvoidsK r k H) :
    ∃ J : Finset (Finset V), IsLinear J ∧ AvoidsK 3 k J ∧
      r * #H ≤ r * #J + (k-1) * Fintype.card V := reduce (by decide) q a

#print axioms one
#print axioms further
#print axioms reduce
#print axioms triples
end Bounds1178.Single
