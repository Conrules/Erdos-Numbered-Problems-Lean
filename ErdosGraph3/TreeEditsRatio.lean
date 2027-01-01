import ErdosGraph3.TreeEditsAverage

/-!
# Sampling with an arbitrary uniformity

Keep the finite-population correction in the favourable direction.
A family marking every set of size t+1 must occupy at least the
fraction (s-t)/s^r on the ordered scale, for every t < s ≤ |S|.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

lemma ratio (a : r ≤ s) (b : s ≤ n) :
    n^r*s.choose r ≤ s^r*n.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have u : n*(s-r) ≤ s*(n-r) := by
      rw [Nat.mul_sub,Nat.mul_sub,mul_comm n s]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ b) _
    have v := Nat.mul_le_mul (ih (by omega)) u
    apply le_of_mul_le_mul_right _ (Nat.succ_pos r)
    rw [mul_assoc _ (s.choose _),mul_assoc _ (n.choose _),Nat.choose_succ_right_eq,
      Nat.choose_succ_right_eq,pow_succ,pow_succ]
    calc
      _ = n^r*s.choose r*(n*(s-r)) := by ring
      _ ≤ _ := v
      _ = _ := by ring

omit [DecidableEq V] in
lemma slot (w : Marks S F t) (u : F ⊆ S.powersetCard r)
    (a : t < s) (b : s ≤ #S) : r ≤ s := by
  obtain ⟨U,i,j⟩ := exists_subset_card_eq b
  by_contra! l
  apply a.not_ge
  rw [←j]
  apply w U i
  intro E e v
  have := (mem_powersetCard.mp (u e)).2
  have := card_le_card v
  omega

theorem polynomial (w : Marks S F t) (u : F ⊆ S.powersetCard r)
    (p : 0 < r) (a : t < s) (b : s ≤ #S) :
    (s-t)*(#S)^r ≤ #F*s^r := by
  have i := slot w u a b
  apply le_of_mul_le_mul_right _ (Nat.choose_pos i)
  calc
    _ = (s-t)*((#S)^r*s.choose r) := mul_assoc _ _ _
    _ ≤ (s-t)*(s^r*(#S).choose r) := Nat.mul_le_mul_left _ (ratio i b)
    _ = s^r*((s-t)*(#S).choose r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sample w u p i b)
    _ = _ := by ring

#print axioms ratio
#print axioms polynomial
end Bounds564.Edits
