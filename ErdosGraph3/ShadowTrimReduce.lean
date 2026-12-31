import ErdosGraph3.ShadowTrimShrink

/-!
# A finite reduction to linear hypergraphs

The loss of uniformity is only ⌊(k−1)/4⌋. This follows
from the bound ⌊(k−3)/2⌋ on the load and the matching
that splits it evenly between the two endpoints.
The edge loss is at most (k−1)² n.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

lemma Shrink.lift {T : Finset V → Finset V} (g : Shrink H r d T)
    (i : d+2 ≤ r) (s : AvoidsK r k H) : AvoidsK (r-d) k (H.image T) := by
  constructor
  · intro e m
    obtain ⟨f,p,rfl⟩ := mem_image.mp m
    exact g.size p
  · intro E u v
    obtain ⟨F,b,rfl⟩ := subset_image_iff.mp u
    have c : #F = k := (card_image_of_injOn ((g.inj i).mono (show (F : Set (Finset V)) ⊆ H
      from b))).symm.trans v
    have p := s.2 F b c
    have q := g.cover s.1 b
    rw [c] at q
    rw [show r-2 = (r-d-2)+d by omega,Nat.mul_add] at p
    omega

def loss (k : ℕ) := (k-1)/4

theorem reduce [Fintype V] (p : 4 ≤ k) (q : loss k+2 ≤ r) (s : AvoidsK r k H) :
    ∃ J : Finset (Finset V), IsLinear J ∧ AvoidsK (r-loss k) k J ∧
      #H ≤ #J + Fintype.card V * (k-1)^2 := by
  have a : Sparse H (r-2) (k-3+3) := by
    rw [Nat.sub_add_cancel (by omega : 3 ≤ k)]
    exact ⟨⟨fun e m => by rw [s.1 e m]; omega⟩,fun F => s.2 F⟩
  obtain ⟨E,b,c,t⟩ := prune a
  have hE : AvoidsK r k E := ⟨fun e m => s.1 e (b m),fun F u => s.2 F (u.trans b)⟩
  have u : ∀ e ∈ E, load E e ≤ 2 * loss k := by
    intro e m
    have := t e m
    unfold loss
    omega
  obtain ⟨T,g⟩ := shrink hE.1 u
  refine ⟨E.image T,g.linear,g.lift q hE,?_⟩
  rw [card_image_of_injOn (g.inj q),show k-1=k-3+2 by omega]
  exact c

#print axioms Shrink.lift
#print axioms reduce
end Bounds1178.Trim
