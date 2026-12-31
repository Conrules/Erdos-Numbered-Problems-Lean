import ErdosGraph3.SkewProfileCost

/-!
# Converting the finite rate to a lower bound for F

This is a pointwise eventual inequality. It makes no
assumption about convergence of F(n,α)/log n.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

def below (α c : ℝ) := ∀ᶠ n : ℕ in atTop, c*log n < (F n α:ℝ)

lemma invert {g : ℕ → ℕ} (p : 0 < c) (q : 0 < d) (w : c*d < m)
    (s : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 0 < n → (t:ℝ)*d ≤ log n → m*t < g n) :
    ∀ᶠ n : ℕ in atTop, c * log n < (g n:ℝ) := by
  let b (n : ℕ) := ⌊log (n:ℝ)/d⌋₊
  have l : Tendsto b atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const q)
  filter_upwards [l.eventually s,l.eventually (linear (sub_pos.mpr w) (c*d)),
    eventually_ge_atTop (1:ℕ)] with n h j i
  have z : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast i)
  have f : (b n:ℝ)*d ≤ log n := (le_div_iff₀ q).mp (Nat.floor_le (by positivity))
  have a : (m:ℝ)*b n < (g n:ℝ) := by exact_mod_cast h n i f
  have v : log (n:ℝ) < ((b n:ℝ)+1)*d := (div_lt_iff₀ q).mp (Nat.lt_floor_add_one _)
  linarith only [j,a,mul_le_mul_of_nonneg_left v.le p.le]

theorem profile (a : proper L) (h : 0 < slack α L)
    (p : 0 < c) (f : c*(2*cost L) < L.length) : below α c := by
  obtain ⟨d,l,r⟩ := exists_between ((lt_div_iff₀' p).mpr f)
  have e : 0 < d := lt_of_le_of_lt (by linarith only [cost_nn L]) l
  exact invert p e ((lt_div_iff₀' p).mp r) (exponential a h l)
#print axioms invert
#print axioms profile
end Bounds563.Profile
