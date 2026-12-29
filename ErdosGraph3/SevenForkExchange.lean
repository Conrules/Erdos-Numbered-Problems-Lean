import ErdosGraph3.SevenForkPairs

/-!
# Reversing the role of opposite pairs

Each ordinary pair of codegree at most two pays for at most
two ordered pairs. A contributing edge pays at most twelve.
The identity holds with all pairs ordered and all diagonal
terms kept explicitly.
-/

noncomputable section
namespace Bounds766.Fork
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c d x y z u v w : V}

variable [Fintype V] {A B : Finset V}

def receive (G : SimpleGraph V) (a b : V) :=
  #(joint G a b)*(#(joint G a b)-1)*coin G a b

def transfer (G : SimpleGraph V) (x y a b : V) :=
  if a ∈ joint G x y ∧ b ∈ joint G x y then
    (if x ≠ y then 1 else 0) * coin G a b else 0

lemma restrict_two (A : Finset V) (f : V → V → ℕ) :
    (∑ a, ∑ b, if a ∈ A ∧ b ∈ A then f a b else 0) = ∑ a ∈ A, ∑ b ∈ A, f a b := by
  have v : univ.filter (· ∈ A) = A := by ext; simp
  simp only [ite_and,Finset.sum_ite_irrel,sum_const_zero,← sum_filter,v]

lemma forward (G : SimpleGraph V) (x y : V) :
    (∑ a, ∑ b, transfer G x y a b) = give G x y := by
  unfold transfer give
  rw [restrict_two]
  by_cases e : x ≠ y
  · simp only [if_pos e,one_mul,sumInside]
  simp [e]

lemma backward (G : SimpleGraph V) (a b : V) :
    (∑ x, ∑ y, transfer G x y a b) = receive G a b := by
  have e (x y : V) :
      a ∈ joint G x y ∧ b ∈ joint G x y ↔ x ∈ joint G a b ∧ y ∈ joint G a b :=
    ⟨fun t => other_side t.1 t.2,fun t => other_side t.1 t.2⟩
  simp only [transfer,e]
  rw [restrict_two]
  simp only [← Finset.sum_mul,pair_count,receive]

theorem balanced (G : SimpleGraph V) :
    (∑ x, ∑ y, give G x y) = ∑ x, ∑ y, receive G x y := by
  have h := sum_comm (s := (univ : Finset (V × V))) (t := (univ : Finset (V × V)))
    (f := fun i j => transfer G i.1 i.2 j.1 j.2)
  simpa only [Fintype.sum_prod_type,forward,backward] using h

lemma receive_low (p : #(joint G x y) ≤ 2) : receive G x y ≤ 2 := by
  have q : #(joint G x y)-1 ≤ 1 := by omega
  have e := Nat.mul_le_mul p q
  unfold receive coin
  split <;> omega

lemma receive_high (p : 2 < #(joint G x y)) :
    receive G x y ≤ 12*(if G.Adj x y then 1 else 0) := by
  unfold receive coin
  split
  next h =>
    obtain ⟨e,t⟩ := h.2.resolve_left p.not_ge
    have := Nat.mul_le_mul t (show #(joint G x y)-1 ≤ 3 by omega)
    rw [if_pos e]
    omega
  simp

theorem budget (no : ¬fork ⊑ G) (x y : V) :
    2*#(joint G x y) + receive G x y ≤
      6+give G x y+(if x = y then 2*D G x else 0) + 12*(if G.Adj x y then 1 else 0) := by
  rcases le_or_gt #(joint G x y) 2 with p|p
  · have := receive_low p
    omega
  exact Nat.add_le_add (pair_budget no x y) (receive_high p)

#print axioms forward
#print axioms backward
#print axioms balanced
#print axioms budget
end Bounds766.Fork
