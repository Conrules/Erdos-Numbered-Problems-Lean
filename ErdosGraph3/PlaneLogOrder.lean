import ErdosGraph3.PlaneLogUniform
import ErdosGraph3.PlaneRepairPlane

/-!
# Erdős 1159: a logarithmic bound for arbitrary planes

For any c > e every finite projective plane of sufficiently
large order q has a point set meeting every line in at least
one and at most c log q points. No coordinates are assumed.

For comparison see Erdős, Silverman and Stein (1983),
Intersection properties of families containing sets of
nearly the same size, and the introduction to Asgarli,
Ghioca and Yip, arXiv:2510.15332. The question asking for
a constant independent of q remains open.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {n d q : ℕ} {a b c p t u v r x y z : ℝ}

open Configuration
open Configuration.ProjectivePlane

theorem orders (w : exp 1 < c) :
    ∀ᶠ q : ℕ in atTop, Solvable (q+1) (c*log q) := by
  obtain ⟨x,e,g⟩ := exists_between w
  obtain ⟨N,h⟩ := eventually_atTop.1 (uniform e)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ),
    scale (x*log 2) (sub_pos.mpr g)] with q v p i
  have u : (1:ℝ) ≤ q := by exact_mod_cast p
  have t : log (↑(q+1):ℝ) ≤ log 2 + log q := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    push_cast
    linarith
  intro P L _ _ A b
  obtain ⟨S,m⟩ := h (q+1) (by omega) P L A b
  have l := mul_le_mul_of_nonneg_left t ((exp_pos 1).trans e).le
  exact ⟨S,m.weaken (by linarith only [i,l])⟩

theorem erdos_1159_log (w : exp 1 < c) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L, order P L = q →
      ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧
        ((S ∩ {p : P | p ∈ l}).ncard : ℝ) ≤ c*log q := by
  filter_upwards [orders w] with q h P L i f t r e
  subst q
  obtain ⟨S,g⟩ := h P L _ (projective P L)
  refine ⟨S,fun l => ?_⟩
  rw [incidence]
  exact ⟨g.1 l,g.2 l⟩
#print axioms orders
#print axioms erdos_1159_log
end Bounds1159
