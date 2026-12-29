import ErdosGraph3.SevenCubeBudget

/-!
# Paths inside a neighbourhood

Two different vertices in N(x) have at most three common
neighbours there, since four would give a copy of K₃,₄.
Count two-step walks, including walks with equal ends.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

lemma count_triple (G : SimpleGraph V) (x a b : V) :
    (∑ y ∈ ns G x, if G.Adj a y ∧ G.Adj b y then 1 else 0) =
    #(triple G x a b) := by
  have e : (ns G x).filter (fun y => G.Adj a y ∧ G.Adj b y) = triple G x a b := by
    ext
    simp
  rw [← sum_filter,e]
  simp

lemma local_square (G : SimpleGraph V) (x y : V) :
    (∑ a ∈ ns G x, ∑ b ∈ ns G x, if G.Adj a y ∧ G.Adj b y then 1 else 0) =
    (#(joint G x y))^2 := by
  have e : (ns G x).filter (fun a => G.Adj a y) = joint G x y := by
    ext
    simp [adj_comm]
  simp only [ite_and,Finset.sum_ite_irrel,sum_const_zero,← sum_filter,e,
    sum_const,smul_eq_mul,mul_one,sq]

theorem exchange_paths (G : SimpleGraph V) (x : V) :
    (∑ y ∈ ns G x, (#(joint G x y))^2) =
    ∑ a ∈ ns G x, ∑ b ∈ ns G x, #(triple G x a b) := by
  simp_rw [← local_square, ← count_triple]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma triple_row (no : ¬corner ⊑ G) (ha : a ∈ ns G x) :
    (∑ b ∈ ns G x, #(triple G x a b)) ≤ 4 * D G x := by
  have p : ∀ b ∈ ns G x, #(triple G x a b) ≤ 3 + if a = b then D G x else 0 := by
    intro b hb
    split
    · exact le_add_left (card_le_card (fun _ h => mem_ns.mpr (mem_triple.mp h).1))
    next ab =>
      exact triple_bound no ⟨(mem_ns.mp ha).ne,(mem_ns.mp hb).ne,ab⟩
  refine (sum_le_sum p).trans_eq ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  simp [ha,D]
  ring

theorem local_energy (no : ¬corner ⊑ G) (x : V) :
    (∑ y ∈ ns G x, (#(joint G x y))^2) ≤ 4 * (D G x)^2 := by
  rw [exchange_paths]
  exact (sum_le_sum fun _ ha => triple_row no ha).trans_eq (by
    rw [sum_const,smul_eq_mul]
    unfold D
    ring)

theorem local_linear (no : ¬corner ⊑ G) (x : V) (t : ℝ) :
    2*t*localEdges G x ≤ t^2*D G x + 4*(D G x:ℝ)^2 := by
  have e (y : V) : 2*t*(#(joint G x y):ℝ) ≤ t^2+(#(joint G x y):ℝ)^2 := by
    nlinarith [sq_nonneg (t-#(joint G x y))]
  unfold localEdges
  rw [Nat.cast_sum,Finset.mul_sum]
  refine (sum_le_sum (fun y _ => e y)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
  exact add_le_add_right (by exact_mod_cast local_energy no x) _

#print axioms exchange_paths
#print axioms local_energy
#print axioms local_linear
end Bounds766.Seven
