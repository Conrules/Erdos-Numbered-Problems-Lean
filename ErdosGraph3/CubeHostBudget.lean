import ErdosGraph3.CubeHostCharge

/-!
# Financing all exceptional blocks at one fibre

Only triples meeting a heavy block and having at most
two witness fibres need contribute. Such a triple has at
most one block with a positive bonus. Its total credits
therefore cost at most three units. We retain the surplus in the estimate.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

def Weak (G : SimpleGraph V) (f : V → U) (i : U) : Prop :=
  (∃ k, Heavy G f i k) ∧ #(witnesses G f i) ≤ 2

def debit (G : SimpleGraph V) (f : V → U) (R : U → U → Prop)
    (i j : U) : ℕ :=
  if Weak G f i then (if j = i then 0 else mark R i j) else 0

def credit (G : SimpleGraph V) (f : V → U) (i j : U) : ℕ :=
  if Weak G f i then (if j ∈ witnesses G f i then 1 else 0) + bonus G f i j else 0

def surplus (G : SimpleGraph V) (f : V → U) (R : U → U → Prop)
    (i : U) : ℕ :=
  if Weak G f i then count R i - mark R i i - 3 else 0

lemma sum_bonus (G : SimpleGraph V) (f : V → U) (i : U) :
    (∑ j, bonus G f i j) ≤ budget G f i := by
  by_cases t : ∃ j, Heavy G f i j ∧ Single G f i j
  · obtain ⟨j,e⟩ := t
    rw [sum_eq_single j,bonus,if_pos e]
    · intro k _ h
      exact if_neg fun p => h (Heavy.unique e.2 p.1)
    simp
  push Not at t
  have z (j : U) : bonus G f i j = 0 := if_neg fun p => t _ p.1 p.2
  simp [z]

lemma sum_debit (R : U → U → Prop) (t : Weak G f i) :
    (∑ j, debit G f R i j) + mark R i i = count R i := by
  unfold count
  have z : ∑ j, (if j = i then mark R i i else 0) = mark R i i := by simp
  rw [← z,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : j = i <;> simp [debit,t,e]

lemma sum_credit (t : Weak G f i) :
    (∑ j, credit G f i j) ≤ 3 := by
  have a : ∑ j, (if j ∈ witnesses G f i then 1 else 0) = #(witnesses G f i) := by
    rw [← card_filter]
    simp
  simp only [credit,if_pos t,sum_add_distrib,a]
  have k := sum_bonus G f i
  unfold budget at k
  have h := t.2
  omega

lemma balanced (G : SimpleGraph V) (f : V → U)
    (h : ∀ i, 3 + mark R i i ≤ count R i) (i : U) :
    (∑ j, credit G f i j) + surplus G f R i ≤ ∑ j, debit G f R i j := by
  by_cases t : Weak G f i
  · rw [surplus,if_pos t]
    have e := sum_debit R t
    have a := sum_credit t
    have z := h i
    omega
  simp [credit,surplus,debit,t]

#print axioms sum_bonus
#print axioms sum_debit
#print axioms sum_credit
#print axioms balanced
end Bounds576.Host
