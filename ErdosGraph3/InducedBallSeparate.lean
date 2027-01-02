import ErdosGraph3.InducedBallRegion

/-!
# Reservoirs with at most one vertex per designated neighbourhood

Designate d neighbours per vertex. Low frequency vertices
occupy at least a 1/(d+1) share, and a greedy choice from them
excludes at most d²+1 vertices at a step.
-/

noncomputable section
namespace Bounds614.Balls
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}

variable {P : V → Finset V}

def users (C : Finset V) (P : V → Finset V) (y : V) :=
  C.filter fun x => y ∈ P x

lemma use_iff : x ∈ users C P y ↔ x ∈ C ∧ y ∈ P x := mem_filter

def light (C : Finset V) (P : V → Finset V) (d : ℕ) :=
  C.filter fun y => #(users C P y) ≤ d

lemma many (h : ∀ x ∈ C, P x ⊆ C ∧ #(P x) = d) :
    #C ≤ (d+1)*#(light C P d) := by
  have w : ∑ y ∈ C, #(users C P y) = #C*d := by
    simp only [users,card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ C, d := by
        refine sum_congr rfl fun x i => ?_
        rw [← card_filter,show (C.filter fun y => y ∈ P x) = P x from
          filter_mem_eq_inter |>.trans (inter_eq_right.mpr (h x i).1)]
        exact (h x i).2
      _ = _ := by simp
  let B := C \ light C P d
  have t : #B*(d+1) ≤ #C*d := by
    rw [← w,← smul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (sdiff_subset : B ⊆ C))
    intro y i
    obtain ⟨a,b⟩ := mem_sdiff.mp i
    exact Nat.lt_of_not_ge (fun u => b (mem_filter.mpr ⟨a,u⟩))
  have s : #B + #(light C P d) = #C := card_sdiff_add_card_eq_card (filter_subset _ _)
  nlinarith [congrArg (d*·) s]

/-- No two selected vertices appear in one designated set. -/
def Separate (C : Finset V) (P : V → Finset V) (A : Finset V) :=
  ∀ x ∈ C, ∀ y ∈ P x, ∀ z ∈ P x, y ∈ A → z ∈ A → y = z

theorem pick (h : ∀ x ∈ C, P x ⊆ C ∧ #(P x) = d)
    (t : (d*d+1)*l ≤ #A) (a : A ⊆ light C P d) :
    ∃ O ⊆ A, #O = l ∧ Separate C P O := by
  induction l generalizing A with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp [Separate]⟩
  | succ l ih =>
    rw [mul_add,mul_one] at t
    obtain ⟨u,i⟩ := card_pos.mp (show 0 < #A by omega)
    let B := insert u ((users C P u).biUnion P)
    have g := (mem_filter.mp (a i)).2
    have e : #B ≤ d*d+1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact (card_biUnion_le_card_mul _ _ d fun x j =>
        (h x (use_iff.mp j).1).2.le).trans (Nat.mul_le_mul_right d g)
    have m := card_le_card (inter_subset_right (s₁:=A) (s₂:=B))
    have k := card_sdiff_add_card_inter A B
    obtain ⟨D,b,c,f⟩ := ih (A:=A \ B) (by omega) (sdiff_subset.trans a)
    have w : u ∉ D := fun r => (mem_sdiff.mp (b r)).2 (mem_insert_self _ _)
    have r : ∀ x ∈ C, u ∈ P x → ∀ y ∈ P x, y ∉ D := by
      intro x j p y q o
      exact (mem_sdiff.mp (b o)).2 (mem_insert_of_mem (mem_biUnion.mpr
        ⟨x,use_iff.mpr ⟨j,p⟩,q⟩))
    refine ⟨insert u D,insert_subset i (b.trans sdiff_subset),
      (card_insert_of_notMem w).trans (by rw [c]),?_⟩
    intro x j y p z q v v'
    rcases mem_insert.mp v with rfl|v1 <;> rcases mem_insert.mp v' with rfl|v2
    · rfl
    · exact (r x j p z q v2).elim
    · exact (r x j q y p v1).elim
    exact f x j y p z q v1 v2

#print axioms many
#print axioms pick
end Bounds614.Balls
