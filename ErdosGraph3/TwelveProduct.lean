import ErdosGraph3.TwelveCore

/-!
# Products of choices with recoverable parameters

We use a lower bound for each fibre of a map, and an elementary
product estimate. These will be applied to the marked edge, its
completion at the level of types, and its free columns and rows.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {s n k : ℕ}

variable {α β : Type*}

def fibre [DecidableEq α] (B : Finset β) (f : β → α) (x : α) :=
  {z ∈ B | f z = x}

@[simp] theorem in_fibre [DecidableEq α] {B : Finset β} {f : β → α} {x : α} {y : β} :
    y ∈ fibre B f x ↔ y ∈ B ∧ f y = x := mem_filter

theorem by_fibres [DecidableEq α] (A : Finset α) (B : Finset β) (f : β → α)
    (h : ∀ x ∈ A, k ≤ #(fibre B f x)) : #A*k ≤ #B := by
  have hs := sum_le_sum h
  unfold fibre at hs
  rw [sum_card_fiberwise_eq_card_filter B A f,sum_const,smul_eq_mul] at hs
  exact hs.trans (card_filter_le _ _)

theorem by_injection (A : Finset α) (B : Finset β) (f : α → β)
    (h : Function.Injective f) (hm : ∀ x ∈ A, f x ∈ B) : #A ≤ #B :=
  card_le_card_of_injOn f hm h.injOn

def product (S : Fin n → Finset V) := Fintype.piFinset S

@[simp] theorem in_product {x : Fin n → V} {S : Fin n → Finset V} :
    x ∈ product S ↔ ∀ i, x i ∈ S i := Fintype.mem_piFinset

theorem product_bound (S : Fin n → Finset V) (h : ∀ i, k ≤ #(S i)) :
    k^n ≤ #(product S) := by
  rw [product,Fintype.card_piFinset]
  have hs := prod_le_prod' (s := univ) (f := fun _ => k) (g := fun i => #(S i))
    (fun i _ => h i)
  simpa using hs

theorem join_inj {x : V} : Function.Injective (@join V n x) := by
  intro f g he
  funext i
  simpa only [join_succ] using congrFun he i.succ

def drop {α : Type*} (r : Fin (n+1) → α) : Fin n → α := fun i => r i.succ

@[simp] theorem drop_join {α : Type*} (x : α) (v : Fin n → α) :
    drop (join x v) = v := by ext i; simp [drop]

#print axioms by_fibres
#print axioms product_bound
end Bounds811.Twelve
