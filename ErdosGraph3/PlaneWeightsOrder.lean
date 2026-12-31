import ErdosGraph3.PlaneWeightsUniform
import ErdosGraph3.PlaneRepairPlane

/-!
# Erdős 1159 for every order q ≥ 2

Pass from block size q+1 to plane order q. This gives
an explicit secondary term with no restriction on the
coordinates of the plane. The question of replacing the
bound by an absolute constant remains open.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

open Configuration
open Configuration.ProjectivePlane

lemma target_order (p : 2 ≤ x) :
    exp 1 * log (x+1) - log (log (x+1)+4)/2 + 14 ≤
      exp 1 * log x - log (log x)/2 + 16 := by
  have a : 0 < x := by linarith
  have b : 0 < log x := log_pos (by linarith)
  have l : log (log x) ≤ log (log (x+1)+4) :=
    log_le_log b (by linarith only [log_le_log a (show x ≤ x+1 by linarith)])
  have g : log (x+1) - log x ≤ 1/2 := by
    rw [← log_div (by positivity) a.ne']
    refine le_trans (log_le_sub_one_of_pos (by positivity)) ?_
    rw [sub_le_iff_le_add,div_le_iff₀ a]
    linarith
  linarith only [l,mul_le_mul_of_nonneg_left g (exp_pos 1).le,exp_one_lt_three]

theorem erdos_1159_explicit (q : ℕ) (p : 2 ≤ q) :
    ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L, order P L = q →
      ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧
        ((S ∩ {p : P | p ∈ l}).ncard : ℝ) ≤
          exp 1 * log q - log (log q)/2 + 16 := by
  intro P L i f t r e
  subst q
  obtain ⟨S,g⟩ := explicit_uniform _ P L _ (projective P L)
  refine ⟨S,fun l => ?_⟩
  rw [incidence]
  refine ⟨g.1 l,(g.2 l).trans ?_⟩
  push_cast
  exact target_order (by exact_mod_cast p)
#print axioms target_order
#print axioms erdos_1159_explicit
end Bounds1159.Greedy
