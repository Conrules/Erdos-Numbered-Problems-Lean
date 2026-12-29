import ErdosGraph3.SevenForkLocal

/-!
# Paying for excess codegree

Each ordered pair contributes one unit for every ordinary
opposite pair of codegree at most two, and also for opposite
edges of codegree three or four. The charge covers twice the
excess over codegree three. The diagonal is charged separately.
-/

noncomputable section
namespace Bounds766.Fork
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c d x y z u v w : V}

variable [Fintype V] {A B : Finset V}

def sumInside (G : SimpleGraph V) (A : Finset V) :=
  ∑ a ∈ A, ∑ b ∈ A, coin G a b

omit [Fintype V] in
lemma pair_count (A : Finset V) :
    (∑ x ∈ A, ∑ y ∈ A, if x ≠ y then 1 else 0) = #A*(#A-1) := by
  have h (x : V) (hx : x ∈ A) :
      (∑ y ∈ A, if x ≠ y then 1 else 0) = #A-1 := by
    have e : A.filter (fun y => x ≠ y) = A.erase x := by
      ext y
      simp [and_comm,ne_comm]
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hx]
  rw [sum_congr rfl h,sum_const,smul_eq_mul]

lemma all_pairs (p : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → coin G a b = 1) :
    #A*(#A-1) ≤ sumInside G A := by
  rw [← pair_count]
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro b hb
  split
  next h => exact (p a ha b hb h).ge
  exact Nat.zero_le _

lemma one_pair (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) (h : coin G a b = 1) :
    2 ≤ sumInside G A := by
  let f := fun x => ∑ y ∈ A, coin G x y
  have e : coin G a b ≤ f a := single_le_sum (f := coin G a) (fun _ _ => Nat.zero_le _) hb
  have p : coin G b a ≤ f b := single_le_sum (f := coin G b) (fun _ _ => Nat.zero_le _) ha
  have q : f a + f b ≤ sumInside G A := by
    rw [← sum_pair ab]
    exact sum_le_sum_of_subset (insert_subset ha (singleton_subset_iff.mpr hb))
  rw [coin_symm,h] at p
  omega

lemma local_bound (no : ¬fork ⊑ G) (xy : x ≠ y) :
    2*#(joint G x y) ≤ 6+sumInside G (joint G x y) := by
  rcases le_or_gt #(joint G x y) 3 with e|e
  · omega
  rcases alternative no xy e with h|⟨v,a,ha,b,hb,ab,p⟩
  · have h₁ := all_pairs h
    have h₂ := Nat.mul_le_mul_left (#(joint G x y))
      (show 2 ≤ #(joint G x y)-1 by omega)
    rw [mul_comm _ 2] at h₂
    omega
  have := one_pair ha hb ab p
  omega

def give (G : SimpleGraph V) (x y : V) := if x ≠ y then sumInside G (joint G x y) else 0

theorem pair_budget (no : ¬fork ⊑ G) (x y : V) :
    2*#(joint G x y) ≤ 6+give G x y+(if x = y then 2*D G x else 0) := by
  by_cases h : x = y
  · subst y
    simp [joint,D,give]
  simp only [give,if_pos h,if_neg h,add_zero]
  exact local_bound no h

#print axioms all_pairs
#print axioms one_pair
#print axioms pair_budget
end Bounds766.Fork
