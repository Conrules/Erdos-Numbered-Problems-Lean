import ErdosGraph3.StarCubicMeeting

/-!
# Three levels of internal edges in a cubic defect neighbourhood

Count the vertices where the triple contains an edge,
a dominating vertex or all three edges. A vertex with
two unpaired neighbours contributes nothing.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

variable (h : Near G m 3)

include h

lemma incomplete (n : ¬ Full G x) : inside G ((gap G).neighborFinset x) ≤ 4 := by
  unfold Full at n
  push Not at n
  obtain ⟨a,b,i,j,e,f⟩ := n
  let S := ((gap G).neighborFinset x).erase a
  have ma := ((gap G).mem_neighborFinset _ _).mpr i
  have mb : b ∈ S := mem_erase.mpr ⟨e.symm,((gap G).mem_neighborFinset _ _).mpr j⟩
  have sz : #S = 2 := by
    unfold S
    rw [card_erase_of_mem ma,card_neighborFinset_eq_degree,h.missing]
  have eq : insert a S = (gap G).neighborFinset x := insert_erase ma
  have w : hit G S a ≤ 1 := by
    rw [hit_card,Nat.cast_le_one]
    have t : S ∩ G.neighborFinset a ⊆ S.erase b := by
      intro z q
      obtain ⟨r,s⟩ := mem_inter.mp q
      rw [mem_neighborFinset] at s
      exact mem_erase.mpr ⟨fun u => f (u ▸ s),r⟩
    exact (card_le_card t).trans (by rw [card_erase_of_mem mb,sz])
  have r := inside_easy G S
  rw [sz,Nat.cast_ofNat] at r
  rw [← eq,inside_insert (by simp [S])]
  linarith only [r,w]

omit h in
lemma inactive (n : ¬ Active G x) : inside G ((gap G).neighborFinset x) = 0 := by
  apply sum_eq_zero
  intro a i
  apply sum_eq_zero
  intro b j
  have e : ¬ G.Adj a b := fun t => n ⟨a,b,((gap G).mem_neighborFinset _ _).mp i,
    ((gap G).mem_neighborFinset _ _).mp j,t⟩
  simp [M,e]

lemma layers :
    second G ≤ 2*((#(actives G):ℝ)+#(hubs G)+#(fulls G)) := by
  have w (x : V) : inside G (rest G x) ≤
      (if Active G x then (2:ℝ) else 0) + (if Hub G x then 2 else 0) +
      (if Full G x then 2 else 0) := by
    rw [← trim]
    by_cases p : Active G x
    · rw [if_pos p]
      by_cases q : Hub G x
      · rw [if_pos q]
        split
        · have b := inside_easy G ((gap G).neighborFinset x)
          rw [card_neighborFinset_eq_degree,h.missing,Nat.cast_ofNat] at b
          linarith only [b]
        next u => linarith only [incomplete h u]
      rw [if_neg q]
      split <;> linarith only [h.three_no_hub q]
    rw [inactive p]
    split_ifs <;> norm_num
  have e := sum_le_sum (s := univ) (fun x _ => w x)
  rw [← second_eq,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at e
  unfold actives hubs fulls
  linarith only [e]

lemma empty_heavy (hx : x ∈ heavy G 2) : inside G (rest G x) = 0 := by
  have a := mem_heavy.mp hx
  have b := h.rest_size x
  have c := inside_easy G (rest G x)
  have u : #(rest G x) = 0 ∨ #(rest G x) = 1 := by omega
  apply (inside_nonneg G _).antisymm'
  rcases u with u|u <;> rw [u] at c <;> norm_num at c <;> exact c

lemma vacant : #(actives G) + #(heavy G 2) ≤ Fintype.card V := by
  have a : Disjoint (actives G) (heavy G 2) := by
    apply Finset.disjoint_left.mpr
    intro x i j
    obtain ⟨a,b,u,v,g⟩ := (mem_filter.mp i).2
    have q : 0 < hit G ((gap G).neighborFinset x) a := by
      rw [hit_card,Nat.cast_pos]
      exact card_pos.mpr ⟨b,mem_inter.mpr ⟨((gap G).mem_neighborFinset _ _).mpr v,
        (G.mem_neighborFinset _ _).mpr g⟩⟩
    have r := single_le_sum (f := hit G ((gap G).neighborFinset x))
      (fun z _ => by rw [hit_card]; positivity) (((gap G).mem_neighborFinset _ _).mpr u)
    exact (q.trans_le r).ne (by rw [← inside,trim,empty_heavy h j])
  rw [← card_union_of_disjoint a]
  exact card_le_univ _

end EvenDegree
#print axioms EvenDegree.incomplete
#print axioms EvenDegree.layers
#print axioms EvenDegree.vacant
end Bounds552.Cubic
