import ErdosGraph3.RamseyLevelDigits

/-!
# The order pattern 2,3,…,r,1

In the special pattern the first r−1 differences are in
strictly increasing order. The last one is smaller than all
of them, and its actual value can be fixed as well.
-/

noncomputable section
namespace Bounds562.Step.Pattern
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r d : ℕ} {i j : Fin n} {x y w : Word n}
  {A B S T U V : Finset (Word n)} {D E J : Finset (Fin n)}
  {p q t u v : Shape} {b : Bool}
  {g : Finset (Word n) → Bool} {c : Finset (Fin n) → Bool}

variable {xs ys : List (Fin n)}

lemma append_top (s : Split i A B) (d : Digits A xs) (h : xs.Pairwise (· < ·)) :
    (xs ++ [i]).Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨h,List.pairwise_singleton _ _,?_⟩
  intro x a y b
  obtain rfl := List.mem_singleton.mp b
  have v := d.coords.mp a
  exact lt_of_le_of_ne (s.maximal (levels_sub subset_union_left v))
    (fun z => s.fresh.1 (z ▸ v))

lemma ascending (a : Form A (back k)) : ∃ xs, Digits A xs ∧ xs.Pairwise (· < ·) := by
  induction k generalizing A with
  | zero => exact ⟨_,.single (by rwa [back,Form] at a),.nil⟩
  | succ k ih =>
    rw [back,Form] at a
    obtain ⟨i,L,R,s,rfl,l,r⟩ := a
    obtain ⟨xs,u,v⟩ := ih l
    rw [Form] at r
    exact ⟨_,.node s u (.single r),append_top s u v⟩

lemma two_digits (a : #B = 2) (h : levels B = {j}) : Digits B [j] := by
  obtain ⟨p,f⟩ := formed (card_pos.mp (show 0 < #B by omega))
  obtain ⟨xs,v⟩ := digits f
  have l : xs.length = 1 := by have := v.length; omega
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp l
  have t : z ∈ levels B := v.coords.mp (by simp)
  rw [h,mem_singleton] at t
  rwa [t] at v

def LastLeast (j : Fin n) (S : Finset (Word n)) :=
  ∃ xs, Digits S (xs ++ [j]) ∧ xs.Pairwise (· < ·) ∧ ∀ i ∈ xs, j < i

theorem RightPair.order (h : RightPair j r S) : LastLeast j S := by
  obtain ⟨i,A,B,s,rfl,l,a,m,p,b⟩ := h
  obtain ⟨xs,d,x⟩ := ascending l
  refine ⟨xs ++ [i],?_,append_top s d x,?_⟩
  · rw [List.append_assoc]
    exact .node s d (two_digits a m)
  intro z u
  rcases List.mem_append.mp u with u|u
  · exact b z (d.coords.mp u)
  rwa [List.mem_singleton.mp u]

#print axioms ascending
#print axioms RightPair.order
end Bounds562.Step.Pattern
