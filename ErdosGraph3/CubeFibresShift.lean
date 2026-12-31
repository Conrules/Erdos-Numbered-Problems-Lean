import ErdosGraph3.CubeFibresClasses

/-!
# Cauchy–Schwarz after adding the selected-set indicator

Shifting the incidence count by q on the selected set
introduces the desired internal edge count as a cross term.
We use only natural-number inequalities.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U W : Type*} [Fintype U] {R : U → U → Prop} {S : Finset U}
  {π : U → W} {q d : ℕ} {x y : U}

def shifted (R : U → U → Prop) (S : Finset U) (q : ℕ) (x : U) :=
  mass R S x + if x ∈ S then q else 0

lemma sum_shifted (reg : ∀ x, count R x = d) (S : Finset U) (q : ℕ) :
    ∑ x, shifted R S q x = #S*(d+q) := by
  unfold shifted
  rw [sum_add_distrib,sum_mass reg,← sum_filter]
  simp [mul_add]

lemma shifted_square (R : U → U → Prop) (S : Finset U) (q : ℕ) :
    ∑ x, (shifted R S q x)^2 = ∑ x, (mass R S x)^2 + 2*q*insideSum R S + #S*q^2 := by
  have e (x : U) : (shifted R S q x)^2 = (mass R S x)^2 +
      (if x ∈ S then 2*q*mass R S x else 0) + if x ∈ S then q^2 else 0 := by
    by_cases h : x ∈ S <;> simp [h,shifted]
    ring
  simp only [e,sum_add_distrib,← sum_filter]
  simp [insideSum,Finset.mul_sum]

theorem lower_mass (reg : ∀ x, count R x = d) (S : Finset U) (q : ℕ) :
    (#S*(d+q))^2 ≤ Fintype.card U*
      (∑ x, (mass R S x)^2 + 2*q*insideSum R S + #S*q^2) := by
  have e := sq_sum_le_card_mul_sum_sq (s := univ) (f := shifted R S q)
  simpa only [sum_shifted reg,shifted_square,card_univ,Nat.cast_id] using e

omit [Fintype U] in
lemma class_bound [Fintype W] (π : U → W) (S : Finset U) :
    #S^2 ≤ Fintype.card W*∑ w, (loadAt π S w)^2 := by
  have a : ∑ w, loadAt π S w = #S :=
    (card_eq_sum_card_fiberwise (show (S : Set U).MapsTo π (univ : Finset W) from
      fun _ _ => mem_univ _)).symm
  have b := sq_sum_le_card_mul_sum_sq (s := univ) (f := loadAt π S)
  simpa only [a,card_univ,Nat.cast_id] using b

#print axioms sum_shifted
#print axioms shifted_square
#print axioms lower_mass
#print axioms class_bound
end Bounds576
