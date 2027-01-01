import ErdosGraph3.LocalMooreClear

/-!
# Triangles under the four-vertex cap

A triangle is an isolated component. Each of its vertices
therefore starts at most four walks of length two.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma isolated (h : Limit G 4 3) (a : G.Adj x y)
    (b : G.Adj x z) (c : G.Adj y z) (d : G.Adj x w) : w = y ∨ w = z := by
  by_contra! l
  let B : Finset V := {w,y,z}
  have s : #B = 3 := by simp [B,l.1,l.2,c.ne]
  have j : ∀ v ∈ B, G.Adj x v := by
    intro v i
    simp only [B,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl|rfl <;> assumption
  have t := h (insert x B) (by rw [card_insert_of_notMem (disjoint_tip j),s])
  rw [add_tip G j,s] at t
  have e := card_pos.mpr (show (edges G B).Nonempty from
    ⟨{y,z},to_pair (by simp [B]) (by simp [B]) c⟩)
  omega

lemma triangle_degree (h : Limit G 4 3) (a : G.Adj x y)
    (b : G.Adj x z) (c : G.Adj y z) (S : Finset V) : deg G S x ≤ 2 := by
  have t : near G S x ⊆ {y,z} := fun w i => by
    simpa only [mem_insert,mem_singleton] using isolated h a b c (mem_near.mp i).2
  exact (card_le_card t).trans_eq (card_pair c.ne)

lemma clear_of_degree (h : Limit G 4 3) (t : 3 ≤ deg G S x) : Clear G S x := by
  intro y i z j e
  have q := triangle_degree h (mem_near.mp i).2 (mem_near.mp j).2 e S
  omega

lemma triangle_row (h : Limit G 4 3) (v : ¬Clear G S x) :
    row G S S x ≤ 4 := by
  unfold Clear at v
  push Not at v
  obtain ⟨y,i,z,j,e⟩ := v
  have a := (mem_near.mp i).2
  have b := (mem_near.mp j).2
  have t (w) (u : w ∈ near G S x) : deg G S w ≤ 2 := by
    rcases isolated h a b e (mem_near.mp u).2 with rfl|rfl
    · exact triangle_degree h a.symm e b S
    exact triangle_degree h b.symm e.symm a S
  have w := sum_le_sum t
  rw [sum_const,smul_eq_mul] at w
  exact w.trans (Nat.mul_le_mul_right 2 (triangle_degree h a b e S))
#print axioms isolated
#print axioms triangle_degree
#print axioms clear_of_degree
#print axioms triangle_row
end Bounds667.Moore
