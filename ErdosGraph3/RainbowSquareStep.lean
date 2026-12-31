import ErdosGraph3.RainbowSquareRectangles

/-!
# A bootstrap for the full range of side sums

One may use the longer side as the row set by transposing.
The side sum of each smaller rectangle is then at most
half the side sum of the original rectangle.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y : Type} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A : Finset X} {B : Finset Y} {i j : Fin n}
  {g : ℝ → ℝ} {ε δ z : ℝ}

open Filter

def Extended (g : ℝ → ℝ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ {X Y : Type} {R : X → Y → Prop} {c : X → Y → Fin n},
    Latin R c → ∀ (A : Finset X) (B : Finset Y), #A ≤ n → #B ≤ n →
      (1 + advance ((#A:ℝ)/n) (g ((#B:ℝ)/n))) * weight R A B ≤
        (#A:ℝ)*#B + δ*n^2

lemma Valid.extend (v : Valid g) (r : RegularValue g) (d : 0 < δ) :
    ∀ᶠ n in atTop, Extended g δ n := by
  obtain ⟨m,e⟩ := exists_nat_gt (2/δ)
  filter_upwards [eventually_ge_atTop m,v _ (show 0 < δ^2/4 by positivity)] with n hn h
  have u := (div_lt_iff₀ d).mp (e.trans_le (Nat.cast_le.mpr hn))
  have p : 0 < (n:ℝ) := by nlinarith
  intro X Y R c t _ _ ha hb
  exact h.improve r p d (by linarith only [u]) t ha hb

lemma Extended.left {f : ℝ → ℝ} (h : Extended g δ n)
    (rec : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a+b ≤ 1 → f (a+b) ≤ advance a (g b))
    (pn : 0 < (n:ℝ)) (t : Latin R c) (ha : #A + #B ≤ n) (hb : #B ≤ #A) :
    (1+f (((#A:ℝ)+#B)/n)) * weight R A B ≤ (#A:ℝ)*#B + δ*n^2 := by
  have k := h t A B (by omega) (by omega)
  have d := rec ((#A:ℝ)/n) ((#B:ℝ)/n) (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hb) pn.le)
    (by rw [← add_div,div_le_one pn]; exact_mod_cast ha)
  rw [← add_div] at d
  exact (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) d) (weight_nn ..)).trans k

theorem Valid.step {f : ℝ → ℝ} (v : Valid g) (r : RegularValue g)
    (rec : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a+b ≤ 1 → f (a+b) ≤ advance a (g b)) :
    Valid f := by
  intro ε h
  filter_upwards [v.extend r h,eventually_ge_atTop 1] with n u hn
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  intro X Y R c t A B e
  rcases le_total #B #A with b|b
  · exact u.left rec p t e b
  have g := u.left rec p t.swap (show #B+#A ≤ n by omega) b
  rw [weight_flip,add_comm (#B:ℝ),mul_comm (#B:ℝ)] at g
  exact g

lemma trivial_rectangles : Valid (fun _ => 0) := by
  intro ε h
  apply Eventually.of_forall
  intro n X Y R c _ A B _
  simpa using (weight_le R A B).trans (le_add_of_nonneg_right
      (show 0 ≤ ε*n^2 by positivity))

#print axioms Valid.extend
#print axioms Valid.step
#print axioms trivial_rectangles
end Bounds810
