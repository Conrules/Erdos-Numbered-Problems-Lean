import ErdosGraph3.SizeBook
import ErdosGraph3.SizeOccupancy

/-!
# Bounds inside red neighbourhoods

If the red independence number is at most k with k ≥ 2, every two vertices
have at most k common neighbours, as a single edge there forces order two.
Inside any neighbourhood, the corresponding bound drops to one.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

open Bounds112 Real

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {k D : ℕ} {p : V} {y : ℝ}

theorem red_pair (no : ¬ H5 ⊑ G) (cap : Cap G S k) (hk : 2 ≤ k)
    (a z : V) (ne : a ≠ z) : deg G (near G S a) z ≤ k := by
  let T := near G (near G S a) z
  change #T ≤ k
  by_cases ind : Independent G.Adj T
  · exact cap T (near_subset.trans near_subset) ind
  unfold Independent at ind
  push Not at ind
  obtain ⟨x,hx,y,hy,_,xy⟩ := ind
  have b : Book G x y a z := ⟨xy,ne,
    (mem_near.mp (mem_near.mp hx).1).2.symm,(mem_near.mp (mem_near.mp hy).1).2.symm,
    (mem_near.mp hx).2.symm,(mem_near.mp hy).2.symm⟩
  have sub : T ⊆ {x,y} := by
    intro v hv
    rw [mem_insert,mem_singleton]
    exact b.rigid no (mem_near.mp (mem_near.mp hv).1).2.symm (mem_near.mp hv).2.symm
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simpa using hk))

theorem red_pair_inside (no : ¬ H5 ⊑ G) (adj : ∀ x ∈ S, G.Adj p x)
    (a : V) (ha : a ∈ S) (z : V) (sz : z ∈ S) (za : z ≠ a) :
    deg G (near G S a) z ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨hx',zx⟩ := mem_near.mp hx
  obtain ⟨hy',zy⟩ := mem_near.mp hy
  obtain ⟨sx,ax⟩ := mem_near.mp hx'
  obtain ⟨sy,ay⟩ := mem_near.mp hy'
  have b : Book G p a x y := ⟨adj a ha,ne,adj x sx,ax,adj y sy,ay⟩
  exact (b.rigid no zx zy).elim (adj _ sz).ne.symm za

theorem red_local (no : ¬ H5 ⊑ G) (cap : Cap G S k) (hk : 2 ≤ k)
    (a z : V) (hz : z ∈ near G S a) : deg G (near G S a) z ≤ k :=
  red_pair no cap hk a z (mem_near.mp hz).2.ne

theorem red_second_local (no : ¬ H5 ⊑ G) (adj : ∀ x ∈ S, G.Adj p x)
    (a : V) (ha : a ∈ S) (z : V) (hz : z ∈ near G S a) :
    deg G (near G S a) z ≤ 1 :=
  red_pair_inside no adj a ha z (mem_near.mp hz).1 (mem_near.mp hz).2.ne.symm

theorem red_order (no : ¬ H5 ⊑ G) (cap : Cap G S k) (hk : 2 ≤ k)
    (red : ∀ x ∈ S, deg G S x ≤ D) (hy : 1 ≤ y) :
    (1 + log y) * (#S : ℝ) ≤ k * (1 + log y + y * (1 + k) + D * 2) :=
  local_order cap red (fun a _ => red_local no cap hk a) hy

theorem red_second_order (no : ¬ H5 ⊑ G) (cap : Cap G S k)
    (adj : ∀ x ∈ S, G.Adj p x) (red : ∀ x ∈ S, deg G S x ≤ D) (hy : 1 ≤ y) :
    (1 + log y) * (#S : ℝ) ≤ k * (1 + log y + y * (1 + 1) + D * 2) := by
  simpa using local_order cap red (red_second_local no adj) hy

#print axioms red_order
#print axioms red_second_order
end Bounds567
