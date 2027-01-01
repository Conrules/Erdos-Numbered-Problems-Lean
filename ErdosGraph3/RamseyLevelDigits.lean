import ErdosGraph3.RamseyLevelForced

/-!
# The sequence of successive highest differences

List the points of a nonempty set of binary words in increasing
order, using the largest differing bit to compare words. Within
a split all left points precede all right points. The sequence
of differences is the left sequence, the splitting coordinate,
then the right sequence. This recursion defines it uniquely.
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

inductive Digits : Finset (Word n) → List (Fin n) → Prop where
  | single {A : Finset (Word n)} : #A = 1 → Digits A []
  | node {A B : Finset (Word n)} {xs ys : List (Fin n)} {i : Fin n} :
      Split i A B → Digits A xs → Digits B ys → Digits (A ∪ B) (xs ++ i :: ys)

theorem digits (h : Form S t) : ∃ xs, Digits S xs := by
  induction t generalizing S with
  | tip => exact ⟨_,.single (by rwa [Form] at h)⟩
  | join p q l r =>
    rw [Form] at h
    obtain ⟨i,A,B,w,rfl,g,v⟩ := h
    obtain ⟨_,x⟩ := l g
    obtain ⟨_,y⟩ := r v
    exact ⟨_,.node w x y⟩

lemma Digits.length (h : Digits S xs) : xs.length+1 = #S := by
  induction h with
  | single x => exact x.symm
  | node i _ _ x y =>
    rw [card_union_of_disjoint i.disjoint,List.length_append,List.length_cons]
    omega

lemma Digits.coords (h : Digits S xs) : i ∈ xs ↔ i ∈ levels S := by
  induction h with
  | @single A x =>
    have f : Form A tip := by rw [Form]; exact x
    simp [f.single_levels]
  | node t _ _ x y =>
    rw [t.trace,List.mem_append,List.mem_cons,mem_insert,mem_union,x,y]
    tauto

theorem Digits.unique_aux (h : Digits S xs) (y : Digits T ys) (a : S = T) :
    xs = ys := by
  induction h generalizing T ys with
  | single x =>
    rw [a] at x
    exact (List.eq_nil_of_length_eq_zero (by have := y.length; omega)).symm
  | node s _ _ l r =>
    cases y with
    | single x =>
      have b := s.small.1
      have c := card_pos.mpr s.left
      rw [a,x] at b
      omega
    | node w g v =>
      obtain ⟨rfl,rfl,rfl⟩ := s.unique w a
      rw [l g rfl,r v rfl]

lemma Digits.unique (h : Digits S xs) (y : Digits S ys) : xs = ys :=
  h.unique_aux y rfl

#print axioms digits
#print axioms Digits.coords
#print axioms Digits.unique
end Bounds562.Step.Pattern
