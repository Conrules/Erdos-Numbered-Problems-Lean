import ErdosGraph3.FourLayerPartition
import Mathlib.Tactic.FinCases

/-!
# Four layers with one missing partner each

The admissible neighbors of a layer are itself and the two layers
in the opposite half. Each distinct pair has two common layers.
The product condition separates their quadratic discriminants.
-/

noncomputable section
namespace Bounds766.Layers
open Finset
open scoped Classical

variable {F : Type*} [Field F] {a b c d : F} {i j k l : Fin 4}

def allow (i j : Fin 4) : Prop := i = j ∨ (i.val < 2 ↔ 2 ≤ j.val)

instance (i j : Fin 4) : Decidable (allow i j) := by
  unfold allow
  infer_instance

lemma flip : allow i j → allow j i := by
  unfold allow
  omega

def layers (i : Fin 4) := univ.filter (allow i)

lemma size_layers : ∀ i, #(layers i) = 3 := by decide

def cover (i j k l : Fin 4) : Prop :=
  ∀ s, allow i s → allow j s → s = k ∨ s = l

instance (i j k l : Fin 4) : Decidable (cover i j k l) := by
  unfold cover
  infer_instance

def separated (t : Fin 4 → F) (i j : Fin 4) : Prop :=
  ∃ k l, cover i j k l ∧ ¬ IsSquare ((t i+t k)*(t j+t k)*((t i+t l)*(t j+t l)))

structure Layout (F : Type*) [Field F] where
  t : Fin 4 → F
  one : Function.Injective t
  two : (2 : F) ≠ 0
  nz : ∀ i, t i ≠ 0
  sep : ∀ {i j}, i ≠ j → separated t i j

lemma Layout.den (L : Layout F) (h : allow i j) : L.t i + L.t j ≠ 0 := by
  by_cases u : i = j
  · rw [u,← two_mul]
    exact mul_ne_zero L.two (L.nz j)
  obtain ⟨k,l,c,r⟩ := L.sep u
  intro e
  apply r
  rcases c j h (Or.inl rfl) with rfl|rfl <;> simp [e]

lemma separated.symm {t : Fin 4 → F} (h : separated t i j) : separated t j i := by
  obtain ⟨k,l,c,r⟩ := h
  refine ⟨k,l,fun s x y => c s y x,?_⟩
  rwa [mul_comm (t j+t k) (t i+t k), mul_comm (t j+t l) (t i+t l)]

lemma disjoint_sign (neg : ¬ IsSquare (-1:F))
    (sa : IsSquare a) (sb : IsSquare b) (za : a ≠ 0) : a ≠ -b := by
  rintro rfl
  obtain ⟨u,rfl⟩ := sb
  exact neg_sq neg (a := u) (by rintro rfl; simp at za) (by simpa [pow_two] using sa)

lemma opposite (neg : ¬ IsSquare (-1:F)) (two : (2:F) ≠ 0)
    (sa : IsSquare a) (sb : IsSquare (-b))
    (za : a ≠ 0) (zb : b ≠ 0) (ne : a+b ≠ 0) :
    ¬ IsSquare ((a+a)*(b+a)*((a+b)*(b+b))) := by
  obtain ⟨u,rfl⟩ := sa
  obtain ⟨v,h⟩ := sb
  rw [neg_eq_iff_eq_neg.mp h]
  have uu : u ≠ 0 := by rintro rfl; simp at za
  have vv : v ≠ 0 := by rintro rfl; simp at h; contradiction
  have w : u*u-v*v ≠ 0 := by
    rw [sub_eq_add_neg,← h,neg_neg]
    exact ne
  convert neg_sq neg (mul_ne_zero (mul_ne_zero (mul_ne_zero two uu) vv) w) using 2
  ring

#print axioms size_layers
#print axioms Layout.den
#print axioms opposite
end Bounds766.Layers
