import ErdosGraph3.FiveCount
import ErdosGraph3.FourGraph

/-!
# The four-vertex core and extension to arbitrary graph labels

The loss from identical slots is at most n. The inequalities below
absorb this loss uniformly even at the smallest possible order.
-/

noncomputable section
namespace Bounds811.Five
open Finset Filter SimpleGraph
open scoped Classical
variable {V X : Type*} [Fintype V] [Fintype X] {m d den k : ℕ} {c : V → V → C m}
  {D : Atlas m} {G : SimpleGraph X} {B : Finset X}

theorem initial_order [Nonempty V] (h : Balanced c d) (hd : 0 < d) :
    m + 1 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [h.order v]
  simp only [C,Fintype.card_fin]
  exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left m hd) _

theorem density [Nonempty V] (ok : D.Valid den) (hm : 0 < m) (hd : 0 < den)
    (hk : den ≤ k) (gap : k * den ≤ (k - den) * (m+1)^3)
    (h : Balanced c d) (pos : 0 < d) : Fintype.card V ^ 4 ≤ k * #(labelled c) := by
  have a := count ok hm h
  have b := gap.trans (Nat.mul_le_mul_left (k-den)
    (Nat.pow_le_pow_left (initial_order h pos) 3))
  have loss : k * den * Fintype.card V ≤ (k-den) * Fintype.card V^4 := by
    simpa only [mul_assoc,pow_succ] using Nat.mul_le_mul_right (Fintype.card V) b
  apply Nat.le_of_mul_le_mul_left _ hd
  have e := congrArg (fun t => t * Fintype.card V^4) (Nat.sub_add_cancel hk)
  nlinarith only [e,loss,Nat.mul_le_mul_left k a]

theorem core [Nonempty V] (ok : D.Valid den) (hm : 0 < m) (hd : 0 < den)
    (hk : den ≤ k) (gap : k * den ≤ (k - den) * (m+1)^3)
    (h : Balanced c d) (pos : 0 < d) : HasFour c := by
  have n : 0 < Fintype.card V^4 := by positivity
  have p := n.trans_le (density ok hm hd hk gap h pos)
  obtain ⟨⟨x,y,z,u⟩,good⟩ := card_pos.mp (Nat.pos_of_mul_pos_left p)
  obtain ⟨nd,col⟩ := (mem_filter.mp good).2
  refine ⟨x,y,z,u,nd,?_⟩
  simp at col ⊢
  grind

theorem graph [NeZero m] (ok : D.Valid den) (hd : 0 < den)
    (hk : den ≤ k) (gap : k * den ≤ (k - den) * (m+1)^3)
    (sz : #B = 4) (build : Grows G B univ) (edges : G.edgeSet.ncard = m) :
    ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD G.edgeSet.ncard] →
      ∀ L : TopEdgeLabeling (Fin n) (Fin G.edgeSet.ncard),
        (∀ i v, ((L.labelGraph i).neighborSet v).ncard = (n-1)/G.edgeSet.ncard) →
        ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  rw [edges]
  filter_upwards [eventually_ge_atTop (m * Fintype.card X + 1)] with n hn
  intro _ L h
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have large : Fintype.card X ≤ (n-1)/m := by
    rw [Nat.le_div_iff_mul_le hm,mul_comm]
    omega
  have pos := (show 0 < #B by omega).trans_le ((card_le_univ B).trans large)
  exact extension_of_core sz build edges.le h large
    (core ok hm hd hk gap (of_edge_labeling h) pos)

#print axioms density
#print axioms graph
end Bounds811.Five
