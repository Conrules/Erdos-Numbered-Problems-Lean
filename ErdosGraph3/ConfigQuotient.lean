import ErdosGraph3.ConfigStars

/-!
# Sharpness for every remainder class

Write s−1 = da+b with 0 ≤ b < a. If n ≥ hs+a and
h,a ≥ 1 then the exact answer is the larger of s−1
and ⌊(dn+b)/(hd+1)⌋. This includes d = 0.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

lemma base_lower (hh : 0 < h) (ha : 0 < a) (u : h*s+a ≤ n) (p : 0 < s) :
    s-1 ≤ ex n (h+1) (h*s+a) s := by
  have t := Nat.mul_le_mul_left h (Nat.sub_le s 1)
  exact build (d := 0) (b := s-1) (t := 1) hh (by omega) (by decide) (by simp) (by simp; omega)

lemma reach (hh : 0 < h) (q : s = d*a+b+1) (w : s ≤ m)
    (i : m*(h*d+1) ≤ d*n+b) : m ≤ ex n (h+1) (h*s+a) s := by
  have g : h*m < n := by
    by_contra! j
    have := Nat.mul_le_mul_left d j
    have r := Nat.zero_le (d*a)
    linarith
  have u : m ≤ d*(n-h*m)+b := by
    have v : n-h*m + h*m = n := by omega
    linarith only [congrArg (fun x => d*x) v,i]
  exact build hh (by omega : h*m+(n-h*m) ≤ n) (by omega) u (by omega)

theorem exact_quotient (hh : 0 < h) (ha : 0 < a) (e : s = d*a+b+1)
    (z : b < a) (u : h*s+a ≤ n) :
    ex n (h+1) (h*s+a) s = max (s-1) ((d*n+b)/(h*d+1)) := by
  have y : 0 < s := by omega
  have q : s ≤ (d+1)*a := by rw [Nat.add_mul,one_mul]; omega
  have p : 0 < h*d+1 := by omega
  refine le_antisymm (ex_le u ?_) (max_le (base_lower hh ha u y) ?_)
  · intro H i j
    by_cases t : s ≤ #H
    · have l := upper_bound i j y q t
      have g := card_le_univ (ground H)
      rw [Fintype.card_fin] at g
      apply le_max_of_le_right
      rw [Nat.le_div_iff_mul_le p]
      linarith only [l,Nat.mul_le_mul_left d g,e]
    · exact le_max_of_le_left (by omega)
  · by_cases j : s ≤ (d*n+b)/(h*d+1)
    · exact reach hh e j (Nat.div_mul_le_self _ _)
    · exact le_trans (by omega) (base_lower hh ha u y)

#print axioms base_lower
#print axioms reach
#print axioms exact_quotient
end Bounds1157
