import ErdosGraph3.ConfigLinkThreshold

/-!
# Explicit coefficients above the integer transition

Normalize the higher-order bound by the product of all
uniformities through which a link was taken. Apply the angle
bound at the base uniformity for four to six edges, and after
one additional trimming step for arbitrary edge counts.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


open Bounds1178

theorem coefficient (a : 2 ≤ t) (b : t < r) (p : 3 ≤ s) (h : 0 < ε)
    (j : (r-t)*s+t+1 ≤ k) (w : Bound (r-t+2) s c) :
    ∀ᶠ n : ℕ in atTop, (↑((r-t+3).ascFactorial (t-2)):ℝ) * ex n r k s ≤
      (c+ε)*(n:ℝ)^t := by
  obtain ⟨z,f,g⟩ := rewrite_parameters a b.le s
  have y := quadratic p w h
  rw [Nat.add_sub_cancel] at y
  have x := lift_bound (by omega : 0 < s) (f.le.trans j) y
  rwa [z,g] at x

theorem general_bound (a : 2 ≤ t) (b : t+2 ≤ r) (p : 4 ≤ s) (h : 0 < ε)
    (j : (r-t)*s+t+1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, (↑((r-t+3).ascFactorial (t-2)):ℝ) * ex n r k s ≤
      (Angles.density (↑(r-t+1 : ℕ)) s + ε)*(n:ℝ)^t := by
  have w := Single.upper p (by omega : 4 ≤ r-t+2)
  rw [show r-t+2-1 = r-t+1 by omega] at w
  exact coefficient a (by omega) (by omega) h j w

theorem small_counts (a : 2 ≤ t) (b : t < r) (p : 4 ≤ s) (q : s ≤ 6)
    (h : 0 < ε) (j : (r-t)*s+t+1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, (↑((r-t+3).ascFactorial (t-2)):ℝ) * ex n r k s ≤
      (Angles.density (↑(r-t+2 : ℕ)) s + ε)*(n:ℝ)^t :=
  coefficient a b (by omega) h j (fun _ y => Components.up_to_six (by omega) p q y)

#print axioms coefficient
#print axioms general_bound
#print axioms small_counts
end Bounds1157.Links
