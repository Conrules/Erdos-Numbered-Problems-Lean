import ErdosGraph3.PiecesGeneral
import ErdosGraph3.Q3Ramsey
import ErdosGraph3.PackTrio

/-!
# Combining clique and extremal estimates

It is enough to find a set Y of at least N/2 vertices
with internal red degree at most 4N/p. A quadratic price c
then suffices whenever 4608 c m² ≤ N p² and 8m ≤ N.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

open Packing Real

variable {V W U : Type*} [Fintype V] [Fintype W]
  {R : SimpleGraph V} {H : SimpleGraph W} {P : SimpleGraph U} {Y : Finset V}
  {N c m d : ℕ} {p : ℝ}

omit [Fintype V] [Fintype W] in
lemma thin_cost (order : N ≤ 2*#Y)
    (pn : 0 ≤ p) (red : p*d ≤ 4*N)
    (bound : 4608*(c:ℝ)*m^2 ≤ (N:ℝ)*p^2) :
    36*c*m^2*d^2 ≤ (#Y)^3 := by
  have a : (N:ℝ) ≤ 2*#Y := by exact_mod_cast order
  have u : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have v := mul_le_mul_of_nonneg_right bound (sq_nonneg (d:ℝ))
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg pn (Nat.cast_nonneg _)) red 2) u
  have e := pow_le_pow_left₀ u a 3
  have h : 36*(c:ℝ)*m^2*d^2 ≤ (#Y:ℝ)^3 := by linarith only [v,w,e]
  exact_mod_cast h

omit [Fintype V] in
lemma thin_fit [Nonempty V] [DecidableRel H.Adj] (q : Quadratic P c)
    (no : ¬P ⊑ R) (count : #H.edgeFinset ≤ m) (active : ∀ x, ∃ y, H.Adj x y)
    (pos : 0 < N) (order : N ≤ 2*#Y) (edges : 8*m ≤ N)
    (pn : 0 ≤ p) (red : ∀ x ∈ Y, p*deg R Y x ≤ 4*N)
    (bound : 4608*(c:ℝ)*m^2 ≤ (N:ℝ)*p^2) : H ⊑ Rᶜ := by
  have yp : 0 < #Y := by omega
  obtain ⟨x,hx,deg⟩ := exists_max_image Y (deg R Y) (card_pos.mp yp)
  have size := size_no_isolates H active
  have t := thin_cost order pn (red x hx) bound
  apply Fits.copy (B := Y)
  apply extend_retained deg (by rw [card_univ]; omega)
  exact (q.supply no H univ).small (retained_clique count yp t univ)

#print axioms thin_cost
#print axioms thin_fit
end Bounds568
