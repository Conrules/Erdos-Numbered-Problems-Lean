import ErdosGraph3.PowerFieldSix

/-!
# Erdős 766. Sharp minimum and stability for six vertices and eight edges

The minimum eventually equals ex(n,K₃,₃−e), with that
pattern as its unique minimizer up to isomorphism. Any
smaller constant than the gap √3/2−2/√7 gives a uniform
separation at scale n√n. The labelled rectangle from the
preceding file shows the leading gap is sharp.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds766.Cut Bounds766.Missing Real Filter
open scoped Topology ENat

variable {n : ℕ} {H K : SimpleGraph (Fin 6)}

theorem six_value :
    ∀ᶠ n : ℕ in atTop, minExtremalNumber n 6 8 = (extremalNumber n hole:ℕ∞) := by
  filter_upwards [eventually_ge_atTop (sufficientOrder 6),ordered] with n hn h
  rw [even_value (a := 3) rfl (by decide) hn hole_shape hole_size rectangle_shape
    rectangle_size (by decide),min_eq_left h.1.le]

theorem six_unique :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin 6), H.edgeSet.ncard = 8 →
      ((extremalNumber n H : ℕ∞) = minExtremalNumber n 6 8 ↔ Nonempty (H ≃g hole)) := by
  filter_upwards [six_value,ordered,ranking] with n v h r
  intro H e
  rw [v]
  constructor
  · intro p
    exact (r H e).1.mp ((show extremalNumber n H = extremalNumber n hole by
      exact_mod_cast p).trans_lt h.1)
  rintro ⟨f⟩
  rw [extremalNumber_congr_right f]

theorem erdos_766_six_eight :
    Tendsto (fun n : ℕ => ((minExtremalNumber n 6 8).toNat:ℝ)/(n*√(n:ℝ)))
      atTop (𝓝 (2/√7)) := by
  apply Fano.hole_limit.congr'
  filter_upwards [six_value] with n h
  rw [h,ENat.toNat_natCast]

theorem separated {c : ℝ} (u : c < √3/2 - 2/√7) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin 6),
      H.edgeSet.ncard = 8 → IsEmpty (H ≃g hole) →
      ((minExtremalNumber n 6 8).toNat:ℝ) + c*n*√(n:ℝ) < extremalNumber n H := by
  filter_upwards [six_value,ranking,(tendsto_order.1 gap_limit).1 c u,
    eventually_gt_atTop (0:ℕ)] with n h r z hn
  intro H e f
  have d : extremalNumber n rectangle ≤ extremalNumber n H := by
    by_contra! t
    obtain ⟨i⟩ := (r H e).1.mp t
    exact f.false i
  rw [lt_div_iff₀ (by positivity)] at z
  rw [h,ENat.toNat_natCast]
  linarith only [z,show (extremalNumber n rectangle:ℝ) ≤ extremalNumber n H by
    exact_mod_cast d]

#print axioms six_value
#print axioms six_unique
#print axioms erdos_766_six_eight
#print axioms separated
end Bounds766.Powers
