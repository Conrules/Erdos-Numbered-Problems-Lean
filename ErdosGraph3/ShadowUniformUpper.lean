import ErdosGraph3.ShadowUniformDensity

/-!
# Erdős 1178: a coefficient of 1/(2r(r−1)(r−2)) for four edges

The conclusion allows all simple r-uniform families.
For r ≥ 4 we include the strict numerical comparison with
the coefficient for linear families in Gishboliner and
Solymosi, Theorem 1.1 with k = 4, arXiv:2606.25931.
In particular the (11,4) coefficient drops from 1/40
to 1/48. This remains a quadratic bound.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

def Avoids (r : ℕ) (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, #e = r) ∧
    ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, ∀ j ∈ H,
      e ≠ f → e ≠ g → e ≠ j → f ≠ g → f ≠ j → g ≠ j →
      4*r - 5 < #(e ∪ f ∪ g ∪ j)

lemma avoids_free {r : ℕ} (p : 3 ≤ r) (a : Avoids r H) : Free H (r-2) where
  size := fun e t => by rw [a.1 e t]; omega
  wide := by
    rintro e f g j b c d s ⟨u,v,w,x,y,z⟩
    have m := a.2 e b f c g d j s u v w x y z
    rw [← union_assoc]
    omega

theorem four_edges {r : ℕ} (p : 3 ≤ r) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Avoids r H →
      (#H:ℝ) ≤ (1 / (2*(r:ℝ)*(r-1)*(r-2)) + ε)*(n:ℝ)^2 := by
  filter_upwards [density (show 1 ≤ r-2 by omega) e] with n a
  intro H b
  have c := a H (avoids_free p b)
  rw [coefficient,Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat,
    sub_add_cancel,show (r:ℝ)-2+1 = r-1 by ring] at c
  exact c

theorem improves {r : ℝ} (p : 4 ≤ r) :
    1 / (2*r*(r-1)*(r-2)) < 2 / (r^2*(2*r-3)) := by
  have q : 0 < r := by linarith
  have a : 0 < r-1 := by linarith
  have b : 0 < r-2 := by linarith
  have c : 0 < 2*r-3 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have m : 0 < 2*r^2 - 9*r + 8 := by linarith only [sq_nonneg (r-4),p]
  linarith only [mul_pos q m]

theorem eleven_four (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Avoids 4 H →
      (#H:ℝ) ≤ (1/48 + ε)*(n:ℝ)^2 := by
  simpa only [Nat.cast_ofNat,show (2:ℝ)*4*(4-1)*(4-2)=48 by norm_num] using
    four_edges (by decide : 3 ≤ 4) e

#print axioms avoids_free
#print axioms four_edges
#print axioms improves
#print axioms eleven_four
end Bounds1178.Blocks
