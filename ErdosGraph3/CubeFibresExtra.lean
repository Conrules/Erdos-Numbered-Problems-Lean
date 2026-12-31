import ErdosGraph3.CubeFibresOrdinary

/-!
# Counting the missing incidences at extra copies

A related pair inside S costs one edge, paid by the
smaller endpoint. There is no diagonal correction when
S contains no loop of the base relation.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U : Type*} {S : Finset U} {R : U → U → Prop}

variable [LinearOrder S]

def toll (R : U → U → Prop) (i j : S) :=
  if i ≤ j then mark R i.val j.val else 0

lemma toll_pair (sym : ∀ ⦃x y⦄, R x y → R y x) (no : ∀ s ∈ S, ¬R s s)
    (i j : S) : toll R i j + toll R j i = mark R i.val j.val := by
  unfold toll
  rcases lt_trichotomy i j with h|h|h
  · simp [h.le,h.not_ge]
  · subst j
    simp [mark,no _ i.property]
  simp [h.le,h.not_ge,mark_sym sym j.val i.val]

lemma fees (sym : ∀ ⦃x y⦄, R x y → R y x) (no : ∀ s ∈ S, ¬R s s) :
    2*(∑ i : S, ∑ j : S, toll R i j) = ∑ i : S, ∑ j : S, mark R i.val j.val := by
  simp_rw [← toll_pair sym no]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j : S => toll R j i),two_mul]

def extraMark (sym : ∀ ⦃x y⦄, R x y → R y x) (i : S) (x : U × Bool) :=
  mark (liftGraph S sym).Adj (.inr i) (.inl x)

lemma missing (sym : ∀ ⦃x y⦄, R x y → R y x) (i : S) (x : U) :
    (∑ b : Bool, extraMark sym i (x,b)) +
      (∑ j : S, if j.val = x then toll R i j else 0) = 2*mark R i.val x := by
  rw [Fintype.sum_bool]
  by_cases hx : x ∈ S
  · let j : S := ⟨x,hx⟩
    have e (k : S) : k.val = x ↔ k = j := ⟨fun q => Subtype.ext q,fun q => by rw [q]⟩
    simp only [e,sum_ite_eq',mem_univ,if_true]
    have p (b : Bool) : permit i (x,b) ↔ b = false ∨ ¬i ≤ j := by
      simp only [permit,e,forall_eq,lt_iff_not_ge]
    by_cases h : i ≤ j <;> by_cases r : R i.val x <;>
      simp [extraMark,mark,liftGraph,base,accepts,p,toll,h,r,show j.val = x from rfl]
  have q (k : S) : k.val ≠ x := fun e => hx (e ▸ k.property)
  have p (b : Bool) : permit i (x,b) := .inr fun k e => (q k e).elim
  by_cases r : R i.val x <;> simp [q,extraMark,mark,liftGraph,base,accepts,p,r]

variable [Fintype U]

lemma extra_degree (sym : ∀ ⦃x y⦄, R x y → R y x) (i : S) :
    (∑ y, extraMark sym i y) + (∑ j : S, toll R i j) = 2*count R i.val := by
  have h := sum_congr (s₁ := univ) rfl fun x _ => missing sym i x
  rw [sum_add_distrib,sum_comm (f := fun x j => if (j:S).val = x then toll R i j else 0)] at h
  rw [Fintype.sum_prod_type]
  simpa only [sum_ite_eq,mem_univ,if_true,← Finset.mul_sum,count] using h

#print axioms fees
#print axioms missing
#print axioms extra_degree
end Bounds576
