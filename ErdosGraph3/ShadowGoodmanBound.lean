import ErdosGraph3.ShadowGoodmanLoss

/-!
# A quantitative Goodman inequality from one-sided cut bounds

For n vertices and every positive integer t the error is
(3^(t²)+1) n L + n³/t. In particular L = o(n²) makes the
negative part of the signed triangle sum o(n³). The proof
is entirely finite.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

variable [Nonempty V] {t : ℕ} {η : ℝ}

theorem signed (h : Cut G L) (p : 0 ≤ L) (q : 0 < t) :
    -(((3:ℝ)^(t^2) + 1) * L * size V + (size V)^3 / t) ≤ surplus G := by
  obtain ⟨g,a,b⟩ := sample h p (t^2)
  have u := a 0 univ univ
  rw [zero_add,max_eq_left (Nat.cast_nonneg _)] at u
  have c := (compare G (t^2) g).trans
    (add_le_add (mul_le_mul_of_nonneg_left (loss h) (Nat.cast_nonneg _)) (total_error b))
  have m := (mul_le_mul_of_nonneg_left u (show 0 ≤ size V by unfold size; positivity)).trans c
  have tq : 0 < (t:ℝ) := by exact_mod_cast q
  have r : ((t^2:ℕ):ℝ) * ((size V)^3 / t) = t*(size V)^3 := by
    rw [Nat.cast_pow,sq,mul_assoc,mul_div_cancel₀ _ tq.ne']
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < ((t^2:ℕ):ℝ) by positivity)).mp
  linarith only [m,r]

def penalty (t : ℕ) (η : ℝ) := ((3:ℝ)^(t^2) + 1)*η + 1/(t:ℝ)

theorem quantitative (h : Cut G (η * (size V)^2)) (p : 0 ≤ η) (q : 0 < t) :
    -(penalty t η * (size V)^3) ≤ surplus G := by
  refine le_trans ?_ (signed h (by unfold size; positivity) q)
  unfold penalty
  exact le_of_eq (by ring)

#print axioms signed
#print axioms quantitative
end Bounds1178.Goodman
