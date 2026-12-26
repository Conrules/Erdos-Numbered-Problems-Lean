import ErdosGraph3.StarForm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The graph of missing pairs

For a four-cycle-free graph, count the endpoints of nonreturning
two-step walks from a vertex. At order m(m+1)+1+r and minimum
degree m+1, with r<m, this forces regularity both in the original
graph and in the graph joining pairs with no common neighbour.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {m r : ℕ} {x y : V}

def gap (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∀ z, G.Adj x z → ¬ G.Adj y z
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,fun z a b => h.2 z b a⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem gap_iff : (gap G).Adj x y ↔ x ≠ y ∧ ∀ z, G.Adj x z → ¬ G.Adj y z :=
  Iff.rfl

variable [Fintype V] [DecidableRel G.Adj]

def reach (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x).biUnion fun a => (G.neighborFinset a).erase x

theorem mem_reach : y ∈ reach G x ↔ y ≠ x ∧ ∃ a, G.Adj x a ∧ G.Adj y a := by
  simp only [reach,mem_biUnion,mem_erase,mem_neighborFinset]
  constructor
  · rintro ⟨a,i,h,b⟩
    exact ⟨h,a,i,b.symm⟩
  · rintro ⟨h,a,i,b⟩
    exact ⟨a,i,h,b.symm⟩

theorem Thin.sum_paths (h : Thin G) (x : V) :
    #(reach G x) = ∑ a ∈ G.neighborFinset x, (G.degree a - 1) := by
  have p : (G.neighborFinset x : Set V).PairwiseDisjoint
      (fun a => (G.neighborFinset a).erase x) := by
    intro a ha b hb ab
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨n,za⟩ := mem_erase.mp hz
    have e := h n.symm ((G.mem_neighborFinset _ _).mp ha)
      ((G.mem_neighborFinset _ _).mp za).symm ((G.mem_neighborFinset _ _).mp hb)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hw).2).symm
    exact ab e
  rw [reach,card_biUnion p]
  refine sum_congr rfl fun a ha => ?_
  have t := ((G.mem_neighborFinset _ _).mp ha).symm
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr t),card_neighborFinset_eq_degree]

theorem partition (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    #(reach G x) + (gap G).degree x + 1 = Fintype.card V := by
  have u : reach G x ∪ (gap G).neighborFinset x = univ.erase x := by
    ext y
    simp only [mem_union,mem_reach,mem_neighborFinset,gap_iff,mem_erase,mem_univ,and_true]
    constructor
    · rintro (a|a)
      · exact a.1
      · exact a.1.symm
    · intro ne
      by_cases a : ∃ z, G.Adj x z ∧ G.Adj y z
      · exact Or.inl ⟨ne,a⟩
      · push Not at a
        exact Or.inr ⟨ne.symm,a⟩
  have d : Disjoint (reach G x) ((gap G).neighborFinset x) := by
    refine Finset.disjoint_left.mpr ?_
    intro y j k
    obtain ⟨a,i,r⟩ := (mem_reach.mp j).2
    exact (gap_iff.mp (((gap G).mem_neighborFinset _ _).mp k)).2 a i r
  rw [← card_neighborFinset_eq_degree,← card_union_of_disjoint d,u,
    card_erase_add_one (mem_univ _),card_univ]

structure Near (G : SimpleGraph V) [DecidableRel G.Adj] (m r : ℕ) : Prop where
  thin : Thin G
  size : Fintype.card V = (m+1)*m+1+r
  red : ∀ x, G.degree x = m+1
  missing : ∀ x, (gap G).degree x = r

theorem regular (h : Thin G) (sz : Fintype.card V = (m+1)*m+1+r) (hr : r < m)
    (b : ∀ x, m+1 ≤ G.degree x) : Near G m r := by
  have e (x : V) := partition G x
  have a (x : V) : G.degree x = m+1 := by
    have q : G.degree x * m ≤ #(reach G x) := by
      rw [h.sum_paths,← card_neighborFinset_eq_degree G x,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun y _ => by have := b y; omega
    by_contra no
    have v := Nat.mul_le_mul_right m (show m+2 ≤ G.degree x by have := b x; omega)
    nlinarith only [sz,e x,hr,q,v,Nat.zero_le ((gap G).degree x)]
  refine ⟨h,sz,a,?_⟩
  intro x
  have t := e x
  rw [h.sum_paths] at t
  simp only [a,Nat.add_sub_cancel,sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at t
  omega

#print axioms regular
end Bounds552
