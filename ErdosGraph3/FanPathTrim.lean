import ErdosGraph3.FanPathCost

/-!
# Trimming the exceptional incidences

Discard an edge if it has at least t common neighbours or
if one local row has more than t entries at level t. Both
surviving conditions are inherited when more edges are
discarded. At most a 12/t fraction of all edges is lost.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

structure Tidy (G : SimpleGraph V) (t : ℕ) : Prop where
  large : 8 ≤ t
  low : ∀ ⦃x y⦄, G.Adj x y → #(joint G x y) < t
  short : ∀ ⦃x y⦄, G.Adj x y → #(row G t x y) ≤ t

def trim (G : SimpleGraph V) (t : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ #(joint G x y) < t ∧
    #(row G t x y) ≤ t ∧ #(row G t y x) ≤ t
  symm := by
    constructor
    rintro x y ⟨p,h,u,v⟩
    exact ⟨p.symm,by rwa [joint_comm],v,u⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma trim_le (G : SimpleGraph V) (t : ℕ) : trim G t ≤ G :=
  fun _ _ h => h.1

lemma joint_le {H : SimpleGraph V} (p : H ≤ G) (x y : V) :
    #(joint H x y) ≤ #(joint G x y) := by
  apply card_le_card
  intro z hz
  exact mem_joint.mpr ⟨p (mem_joint.mp hz).1,p (mem_joint.mp hz).2⟩

lemma tidy (G : SimpleGraph V) (h : 8 ≤ t) : Tidy (trim G t) t := by
  refine ⟨h,fun _ _ xy => (joint_le (trim_le G t) _ _).trans_lt xy.2.1,?_⟩
  intro x y xy
  apply le_trans _ xy.2.2.1
  apply card_le_card
  intro z hz
  obtain ⟨xz,yz,b⟩ := mem_row.mp hz
  exact mem_row.mpr ⟨xz.1,yz,b.trans (joint_le (trim_le G t) y z)⟩

lemma spent (t : ℕ) (xy : G.Adj x y) :
    t ≤ (if (trim G t).Adj x y then t else 0) +
      spike G t x y + #(row G t x y) + #(row G t y x) := by
  by_cases p : (trim G t).Adj x y
  · rw [if_pos p]; omega
  by_cases s : t ≤ #(joint G x y)
  · unfold spike; rw [if_pos s]; omega
  have : ¬(#(row G t x y) ≤ t ∧ #(row G t y x) ≤ t) :=
    fun a => p ⟨xy,lt_of_not_ge s,a⟩
  omega

lemma retained (G : SimpleGraph V) (t : ℕ) (x : V) :
    ∑ y ∈ ns G x, (if (trim G t).Adj x y then t else 0) = t*D (trim G t) x := by
  have s : (ns G x).filter ((trim G t).Adj x) = ns (trim G t) x := by
    ext y
    rw [mem_filter,mem_ns,mem_ns]
    exact and_iff_right_of_imp fun h => h.1
  rw [← sum_filter,s,sum_const,smul_eq_mul,mul_comm]
  rfl

theorem trim_size (no : ¬fan ⊑ G) (h : 8 ≤ t) :
    t*G.edgeSet.ncard ≤ t*(trim G t).edgeSet.ncard + 12*G.edgeSet.ncard := by
  have p := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := ns G x) fun y hy => spent t (mem_ns.mp hy)
  simp only [sum_add_distrib,retained,sum_const,smul_eq_mul,← Finset.mul_sum,
    ← Finset.sum_mul] at p
  rw [swap_sum G (fun x y => #(row G t x y))] at p
  have left : ∑ x, #(ns G x) = 2*G.edgeSet.ncard := total_degree G
  rw [left,total_degree] at p
  have l := spike_total G t
  have u := high_total no h
  unfold cost at l u
  linarith only [p,l,u]

#print axioms trim_le
#print axioms tidy
#print axioms trim_size
end Bounds766.Fan
