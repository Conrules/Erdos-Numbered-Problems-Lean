import ErdosGraph3.PairStarSublist

/-!
# The cost of a signed increment

A large increment with both degree conditions forces a deviation,
an oversized old block, or a lower-tail failure of the whole star.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

variable {D : X → V → ℝ}

variable {P : X → Prop} {Q : Y → Prop}

def jump (μ : Law V) (D : X → V → ℝ) (G : Y → V → ℝ) (P : X → Prop) (Q : Y → Prop)
    (a : ℝ) (s : X × Y) := both P Q s ∧ a < swing μ D G s

lemma Kernel.deviation (w : Range n L δ b) (i : k ≤ n)
    (u : Kernel μ σ F k L H δ) (v : Kernel μ τ G k L H δ)
    (l : ∀ x t, |D x t| ≤ F x t) :
    pr (σ.prod τ) (deviate μ F D G (exp (k*δ)) b) ≤ noise n L H b := by
  have z := w.nonneg
  have s : (k:ℝ) ≤ n := by exact_mod_cast i
  apply le_trans (signed v.test (one_le_exp (by positivity)) w.bpos
    (exp_pos _).le (fun x t => (u.values x t).2) l σ)
  rw [mul_assoc (4:ℝ),mul_assoc (k:ℝ),←exp_add,noise]
  have r : exp (k*L-H + k*L) ≤ exp (2*n*L-H) :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right s w.cap])
  apply div_le_div_of_nonneg_right _ w.bpos.le
  linarith only [mul_le_mul s r (exp_pos _).le (Nat.cast_nonneg n)]

omit [Fintype X] [Fintype Y] in
lemma offset (w : Range n L δ b) (i : k ≤ n)
    (s : X × Y) (h : jump μ D G P Q (a+4*b) s) (j : 0 ≤ z μ F s.1) :
    (high μ F b s.1 ∨ deviate μ F D G (exp (k*δ)) b s) ∨
      fail μ (join F G) (both P Q) a s := by
  by_cases x : 1+b < z μ F s.1
  · exact .inl (.inl x)
  by_cases y : z μ (join F G) s < 1-a
  · exact .inr ⟨h.1,y⟩
  have e : (k:ℝ) ≤ 2*n := by exact_mod_cast (show k ≤ 2*n by omega)
  have r := exp_cut w.bpos w.small ((mul_le_mul_of_nonneg_right e w.nonneg).trans w.size)
  left; right
  unfold deviate
  linarith only [mul_le_mul_of_nonneg_right r j,le_of_not_gt x,
    mul_le_mul_of_nonneg_left (le_of_not_gt x) w.bpos.le,
    mul_le_mul_of_nonneg_left w.small w.bpos.le,le_of_not_gt y,h.2]

theorem Checked.increment (w : Range (k+k) L δ b) (d : Odd p) (h : 1 ≤ k)
    (u : Checked μ σ F P k (k+k) p L H b δ)
    (v : Checked μ τ G Q k (k+k) p L H b δ) (l : ∀ x t, |D x t| ≤ F x t) :
    pr (σ.prod τ) (jump μ D G P Q (tol (k+k) b+4*b)) ≤
      2 * noise (k+k) L H b + (↑(k+k:ℕ)-1:ℝ)*unitError (k+k) p L H b := by
  have a : pr (σ.prod τ) (fun s => high μ F b s.1) ≤ noise (k+k) L H b := by
    rw [event,split]
    simp only [mean_const]
    rw [←event]
    exact u.kernel.upper w (by omega)
  have g := u.kernel.deviation w (by omega) v.kernel l
  have c := (u.merge w d h le_rfl v).lower
  rw [two_mul]
  refine le_trans (Star.union _ (fun s t =>
    offset w (Nat.le_add_right k k) s t (u.kernel.nonneg s.1))) ?_
  exact add_le_add ((Star.union _ (fun _ r => r)).trans (add_le_add a g)) c

#print axioms Kernel.deviation
#print axioms Checked.increment
end Bounds562.Star
