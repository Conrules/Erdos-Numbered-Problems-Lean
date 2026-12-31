import ErdosGraph3.ConfigLinkCount
import Mathlib.Data.Fin.Embedding

/-!
# Finite inequalities for iterated links

Taking all u-vertex links leaves exactly n vertices when the
original order is n + u. We also give the weaker estimate
with the same order on both sides, for asymptotic use.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


theorem falling (p : 0 < s) (q : v ≤ n) (r u : ℕ) :
    (r+u).descFactorial u * ex (n+u) (r+u) (v+u) s ≤
      (n+u).descFactorial u * ex n r v s := by
  induction u with
  | zero => simp
  | succ u ih =>
    simp only [Nat.add_succ,Nat.succ_descFactorial_succ]
    have h := step p (Nat.add_le_add_right q u) (r+u)
    calc
      _ = (r+u).descFactorial u * ((r+u+1)*ex (n+u+1) (r+u+1) (v+u+1) s) := by
        rw [mul_assoc,mul_left_comm]
      _ ≤ (r+u).descFactorial u * ((n+u+1)*ex (n+u) (r+u) (v+u) s) :=
        Nat.mul_le_mul_left _ h
      _ = (n+u+1)*((r+u).descFactorial u * ex (n+u) (r+u) (v+u) s) := by ring
      _ ≤ _ := by rw [mul_assoc (n+u+1)]; exact Nat.mul_le_mul_left _ ih

theorem choose (p : 0 < s) (q : v ≤ n) (r u : ℕ) :
    (r+u).choose u * ex (n+u) (r+u) (v+u) s ≤
      (n+u).choose u * ex n r v s := by
  have w := falling p q r u
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,mul_assoc,mul_assoc] at w
  exact (Nat.le_of_mul_le_mul_left w (Nat.factorial_pos u))

lemma host (p : 0 < s) (q : v ≤ m) (i : m ≤ n) (r : ℕ) :
    ex m r v s ≤ ex n r v s := by
  obtain ⟨H,b,a,c⟩ := attained m r v p q
  obtain ⟨d,e⟩ := (rename_iff (Fin.castLEEmb i)).mpr ⟨b,a⟩
  rw [← c,← rename_card (Fin.castLEEmb i) H]
  exact le_ex d e

theorem iterate (p : 0 < s) (q : v + u ≤ n) (r : ℕ) :
    (r+1).ascFactorial u * ex n (r+u) (v+u) s ≤ n^u * ex n r v s := by
  have h := falling p (by omega : v ≤ n-u) r u
  rw [Nat.sub_add_cancel (by omega : u ≤ n),Nat.add_descFactorial_eq_ascFactorial r] at h
  exact h.trans (Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (host p (by omega)
    (Nat.sub_le n u) r))

#print axioms falling
#print axioms choose
#print axioms host
#print axioms iterate
end Bounds1157.Links
