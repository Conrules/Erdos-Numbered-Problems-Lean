import ErdosGraph3.TriangleChoicesBlock

/-!
# Iterating on disjoint supports

At each step discard the tests whose bits intersect the chosen
support. Under a width bound d the fraction remaining after m
tests is at most (1−2⁻ᵈ)ᵐ.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {X Y : Type} [DecidableEq Y]
  {D B : Finset Y} {x y : X} {A Z : Finset X}
  {U : X → Finset Y} {f : X → Finset Y} {d r m n k b w t : ℕ}

structure Tests (Z : Finset X) (U f : X → Finset Y) (d t : ℕ) : Prop where
  pos : 1 ≤ t
  pattern : ∀ x ∈ Z, f x ⊆ U x
  width : ∀ x ∈ Z, #(U x) ≤ d
  overlap : ∀ x ∈ Z, #(Z.filter fun y => ¬Disjoint (U x) (U y)) ≤ t

lemma Tests.left (h : Tests Z U f d t) (a : A ⊆ Z) (i : x ∈ A) :
    #A ≤ #(tail U A x) + t := by
  have b := (card_le_card (filter_subset_filter
    (fun y => ¬Disjoint (U x) (U y)) a)).trans (h.overlap x (a i))
  rw [tail,← card_filter_add_card_filter_not (fun y => Disjoint (U x) (U y))]
  exact Nat.add_le_add_left b _

lemma relax (g : m * k ≤ n * (k-1)) (j : 1 ≤ k) (l : k ≤ w) :
    m*w ≤ n*(w-1) := by
  have a := Nat.le_of_mul_le_mul_right
    (g.trans (Nat.mul_le_mul_left n (show k-1 ≤ k by omega))) j
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show k + b - 1 = k-1+b by omega,mul_add,mul_add]
  exact Nat.add_le_add g (Nat.mul_le_mul_right _ a)

variable [Fintype Y]

lemma Tests.step (h : Tests Z U f d t) (a : A ⊆ Z) (i : x ∈ A) :
    #(missed U f A) * 2^d ≤ #(missed U f (tail U A x)) * (2^d - 1) :=
  relax (block i (h.pattern _ (a i))) (Nat.succ_le_of_lt (by positivity))
    (Nat.pow_le_pow_right (by decide) (h.width _ (a i)))

theorem Tests.repeat_bound (h : Tests Z U f d t) (a : A ⊆ Z) (l : t*m ≤ #A) :
    #(missed U f A) * (2^d)^m ≤ Fintype.card (Finset Y) * (2^d-1)^m := by
  induction m generalizing A with
  | zero => simp only [pow_zero,mul_one];exact card_le_univ _
  | succ m ih =>
    rw [Nat.mul_succ] at l
    have p := h.pos
    obtain ⟨x,i⟩ := card_pos.mp (show 0 < #A by omega)
    have w := h.left a i
    have b := ih ((show tail U A x ⊆ A from filter_subset _ _).trans a) (by omega)
    rw [pow_succ',pow_succ,← mul_assoc,← mul_assoc]
    refine (Nat.mul_le_mul_right _ (h.step a i)).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ b
#print axioms Tests.left
#print axioms relax
#print axioms Tests.step
#print axioms Tests.repeat_bound
end Bounds667.Choices
