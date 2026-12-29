import ErdosGraph3.PiecesThin

/-!
# Conditional implications for Erdős 567 and 568

Under the respective quadratic clique test these estimates
give exponent 6/5 for K₃,₃ and 10/9 for the 3-cube. The clique
tests themselves are assumptions. The estimates use no
degree or coloring restriction on the m-edge target.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

open Packing Real
variable {V W : Type*} [Fintype V] [Fintype W]
  {N c m : ℕ}

lemma thin_price {s a z : ℕ} (sp : 0 < s) (zp : 0 < z) {p : ℝ}
    (key : p^s = (N:ℝ)^a)
    (bound : (4608*c*m^2*z^2)^s ≤ N^(s+a*2)) :
    4608*(c:ℝ)*m^2 ≤ (N:ℝ)*(p/z)^2 := by
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ sp.ne' (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [mul_pow (N:ℝ),← pow_mul,mul_comm 2 s,pow_mul,key,← pow_mul,← pow_add]
  exact_mod_cast bound

theorem erdos_568_trio (q : Quadratic K33 c)
    (R : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 2 ≤ N) (count : #H.edgeFinset ≤ m)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 8*m ≤ N)
    (bound : (4608*c*m^2)^3 ≤ N^5) : K33 ⊑ R ∨ H ⊑ Rᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  have l : Restricted R 3 2 := restricted_of_missing le_rfl no
  obtain ⟨B,sz,red⟩ := trio_prune eq pos l
  let _ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  apply thin_fit q no count active (by omega) sz edges (by positivity) red
  have k : ((N:ℝ)^((1:ℝ)/3))^3 = (N:ℝ)^1 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  simpa using thin_price (by decide) (by decide : 0 < 1) k
    (m := m) (c := c) (by simpa using bound)

theorem erdos_568_cube (q : Quadratic Cube.Q3 c)
    (R : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (count : #H.edgeFinset ≤ m)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 8*m ≤ N)
    (bound : (4608*c*m^2*512^2)^5 ≤ N^9) : Cube.Q3 ⊑ R ∨ H ⊑ Rᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨B,sz,red⟩ := Cube.cube_upper_part R no eq pos
  let _ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  apply thin_fit q no count active pos sz edges (by positivity) red
  have k : ((N:ℝ)^((2:ℝ)/5))^5 = (N:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  simpa using thin_price (by decide) (by decide : 0 < 512) k (m := m) (c := c) bound

#print axioms thin_price
#print axioms erdos_568_trio
#print axioms erdos_568_cube
end Bounds568
