import ErdosGraph3.LatinCompute
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two complementary rainbow rectangles

In two Latin rows every label occurs twice. If four columns cover
each label once, the other four must do the same. This lets us use
both selections while charging a faulty entry at most once.
-/

namespace Bounds811.Latin
open Finset

variable {L : I → I → I} {i j : I} {f g : J → I}

theorem Rectangle.partner (h : Square L) (r : Rectangle L i j f) :
    ∃ g, Rectangle L i j g ∧ ∀ k l, f k ≠ g l := by
  let u : Perm := Equiv.ofBijective (L i)
    (Finite.injective_iff_bijective.mp (h.1 i))
  let g (k : J) := u.symm (L j (f k))
  have e (k : J) : L i (g k) = L j (f k) := u.apply_symm_apply _
  have sep (k l : J) : f k ≠ g l := by
    intro eq
    have bad : (k,true) = (l,false) := r (by simp [paint,eq,e])
    simp at bad
  have inj : Function.Injective g :=
    u.symm.injective.comp ((h.1 j).comp r.columns)
  have off (k l : J) : L i (g k) ≠ L j (g l) := by
    rw [e]
    exact (h.1 j).ne (sep k l)
  refine ⟨g,?_,sep⟩
  rintro ⟨k,b⟩ ⟨l,d⟩ eq
  cases b <;> cases d <;> simp [paint] at eq
  · rw [inj (h.1 j eq)]
  · exact (off l k eq.symm).elim
  · exact (off k l eq).elim
  · rw [inj (h.1 i eq)]

theorem twin (h : Square L) :
    ∃ i j, i ≠ j ∧ ∃ f g, Rectangle L i j f ∧ Rectangle L i j g ∧ ∀ k l, f k ≠ g l := by
  obtain ⟨i,j,ne,f,r⟩ := rainbow h
  obtain ⟨g,t,sep⟩ := r.partner h
  exact ⟨i,j,ne,f,g,r,t,sep⟩

theorem charge (r : Rectangle L i j f) (s : Rectangle L i j g)
    (sep : ∀ k l, f k ≠ g l) (w : I → ℕ) :
    (∑ k, w (f k)) + (∑ k, w (g k)) ≤ ∑ z, w z := by
  have dis : Disjoint (univ.image f) (univ.image g) := by
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    obtain ⟨l,_,e⟩ := mem_image.mp hw
    exact sep k l e.symm
  suffices ∑ z ∈ univ.image f ∪ univ.image g, w z ≤ ∑ z, w z by
    rwa [sum_union dis,sum_image r.columns.injOn,sum_image s.columns.injOn] at this
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

#print axioms twin
end Bounds811.Latin
