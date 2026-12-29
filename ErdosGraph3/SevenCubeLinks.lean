import ErdosGraph3.SevenCubeWitness

/-!
# An intersection estimate in each neighbourhood

On N(x), R joins distinct vertices with at least two common
neighbours, F joins nonadjacent vertices with at least three.
For every oriented F-edge ab, at most one vertex is both an
F-neighbour of a and an R-neighbour of b.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

def high (G : SimpleGraph V) (x a : V) :=
  (ns G x).filter fun b => a ≠ b ∧ ¬ G.Adj a b ∧ 3 ≤ #(joint G a b)

def seen (G : SimpleGraph V) (x a : V) :=
  (ns G x).filter fun b => a ≠ b ∧ 2 ≤ #(joint G a b)

lemma high_symm (xa : a ∈ ns G x) (ab : b ∈ high G x a) : a ∈ high G x b := by
  obtain ⟨_,ne,p,q⟩ := mem_filter.mp ab
  exact mem_filter.mpr ⟨xa,ne.symm,fun h => p h.symm,by rwa [joint_comm]⟩

lemma high_joint (no : ¬corner ⊑ G) (xa : a ∈ ns G x) (ab : b ∈ high G x a)
    (c₀ : c ∈ high G x a ∩ seen G x b) : joint G a b ⊆ ns G c := by
  obtain ⟨e,f⟩ := mem_inter.mp c₀
  obtain ⟨xb,n,h,p⟩ := mem_filter.mp ab
  obtain ⟨xc,l,t,q⟩ := mem_filter.mp e
  obtain ⟨_,s,r⟩ := mem_filter.mp f
  exact forced_neighbour no (mem_ns.mp xa) (mem_ns.mp xb) (mem_ns.mp xc) ⟨n,l,s⟩ h t p q r

theorem cross_count (no : ¬corner ⊑ G) (xa : a ∈ ns G x) (ab : b ∈ high G x a) :
    #(high G x a ∩ seen G x b) ≤ 1 := by
  obtain ⟨_,ne,_,p⟩ := mem_filter.mp ab
  obtain ⟨u,v,w,hu,hv,hw,t⟩ := two_lt_card_iff.mp p
  have both (r : V) (h : joint G a b ⊆ ns G r) : r ∈ triple G u v w :=
    mem_triple.mpr ⟨(mem_ns.mp (h hu)).symm,(mem_ns.mp (h hv)).symm,(mem_ns.mp (h hw)).symm⟩
  have qa := both a inter_subset_left
  have qb := both b inter_subset_right
  apply card_le_one.mpr
  intro c hc z hz
  by_contra cz
  have qc := both c (high_joint no xa ab hc)
  have qz := both z (high_joint no xa ab hz)
  have h := triple_bound no (a := u) (b := v) (c := w) t
  exact h.not_gt (three_lt_card_iff.mpr ⟨a,b,c,z,qa,qb,qc,qz,ne,
    (mem_filter.mp (mem_inter.mp hc).1).2.1, (mem_filter.mp (mem_inter.mp hz).1).2.1,
    (mem_filter.mp (mem_inter.mp hc).2).2.1, (mem_filter.mp (mem_inter.mp hz).2).2.1,cz⟩)

theorem edge_sum (no : ¬corner ⊑ G) (xa : a ∈ ns G x) (ab : b ∈ high G x a) :
    #(high G x a) + #(seen G x b) ≤ D G x + 1 := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset (filter_subset ..) (filter_subset ..)))
    (cross_count no xa ab)

#print axioms cross_count
#print axioms edge_sum
end Bounds766.Seven
