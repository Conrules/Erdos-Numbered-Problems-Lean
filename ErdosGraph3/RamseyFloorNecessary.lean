import ErdosGraph3.RamseyFloorHigh

/-!
# A lower bound on the common threshold

The boundary example is the one in Section 9 of arXiv:2612.00040.
At input size r the empty r-graph on r-1 vertices qualifies, but
avoiding the first target r+1 forces every output edge to have the
other colour.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {c : Finset (Fin n) → Bool}

lemma one_side {V : Type} (h : Off V r r k) [Fintype V] : Fintype.card V < k := by
  obtain ⟨c,a,b⟩ := h
  by_contra! v
  rw [←card_univ] at v
  obtain ⟨S,_,w⟩ := exists_subset_card_eq v
  apply b S w
  intro E _ e
  cases l : c E
  · rfl
  apply False.elim
  apply a E e
  intro X i j
  rwa [eq_of_subset_of_card_le i (e.trans j.symm).le]

lemma room_pow (i : 4 ≤ r) : r+2 ≤ 2^(r-1) := by
  induction r, i using Nat.le_induction with
  | base => decide
  | succ r i ih =>
    rw [show r+1-1 = r-1+1 by omega,pow_succ]
    omega

theorem obstruction (i : 4 ≤ r) :
    Off (Fin (r-1)) r r r ∧ ¬Off (Word (r-1)) (r+1) (r+1) (r+2) := by
  constructor
  · apply off_diag.mpr
    have := size_le r r
    omega
  intro h
  have w := one_side h
  simp [Word] at w
  exact (room_pow i).not_gt w

def Threshold (r N : ℕ) := ∀ k ≥ N, ∀ n, Off (Fin n) r k k →
  Off (Word n) (r+1) (k+1) (k+2)

lemma necessary (p : 4 ≤ r) (h : Threshold r m) : r < m := by
  by_contra! g
  obtain ⟨x,y⟩ := obstruction p
  exact y (h r g _ x)

#print axioms obstruction
#print axioms necessary
end Bounds562.Step.Low
