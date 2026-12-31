import ErdosGraph3.ShadowManyLinear

/-!
# Erdős 1178: the linear (k(r−2)+3,k) bound for all k ≥ 4

For fixed k the new coefficient decays as r⁻⁴. The explicit
comparison is with Theorem 1.1 of Gishboliner and Solymosi,
A simple counting argument for dense linear hypergraphs,
arXiv:2606.25931. We compare the main coefficients only.
-/

noncomputable section
namespace Bounds1178.Many
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

open Cliques

def AvoidsK (r k : ℕ) (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, #e = r) ∧
    ∀ F ⊆ H, #F = k → k*(r-2)+3 < #(F.biUnion id)

def IsLinear (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → #(e ∩ f) ≤ 1

lemma to_sparse (p : 3 ≤ r) (a : AvoidsK r k H) : Sparse H (r-2) k where
  shape := ⟨fun e u => by rw [a.1 e u]; omega⟩
  wide := fun F => a.2 F

lemma to_linear (a : Shape H h) (l : IsLinear H) : Linear H h := by
  intro e f p q t
  by_contra d
  have u := card_union_add_card_inter e f
  rw [a.size p,a.size q] at u
  have := l e p f q d
  omega

theorem linear_upper (t : 3 ≤ r) (s : 4 ≤ k) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H → IsLinear H →
      (#H:ℝ) ≤ (((k:ℝ)-3)*leading r + ε)*(n:ℝ)^2 := by
  filter_upwards [linear (show 1 ≤ r-2 by omega) (k-3) u] with n f
  intro H b l
  have a := to_sparse t b
  simp only [Nat.sub_add_cancel (by omega : 3 ≤ k)] at f
  have w := f H a (to_linear a.shape l)
  rw [leading_eq t,Nat.cast_sub (by omega : 3 ≤ k),Nat.cast_ofNat] at w
  exact w

theorem beats_counting {r k : ℝ} (p : 6 ≤ r) (q : 4 ≤ k) (m : 3*(k-3) < r) :
    (k-3)*leading r < (k-2) / (r^2*((r-2)*(k-2)+1)) := by
  have a : 0 < r := by linarith
  have d : 0 < r-2 := by linarith
  have e : 0 < k-2 := by linarith
  have f : 0 ≤ k-3 := by linarith
  have w : r^4 * leading r ≤ 3 := by
    refine (scale (by linarith : 3 ≤ r)).trans ?_
    have b : 9/r ≤ 3/2 := (div_le_iff₀ a).mpr (by linarith)
    linarith
  apply (mul_lt_mul_iff_right₀ (pow_pos a 4)).mp
  refine lt_of_lt_of_le (b := r) (by
    linarith only [mul_le_mul_of_nonneg_left w f,m]) ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have z : 0 ≤ 2*k-5 := by linarith
  linarith only [mul_nonneg z (pow_nonneg a.le 3)]

#print axioms to_sparse
#print axioms to_linear
#print axioms linear_upper
#print axioms beats_counting
end Bounds1178.Many
