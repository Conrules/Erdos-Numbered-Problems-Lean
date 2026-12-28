import ErdosGraph3.RareH5

/-!
# A linear edge-budget version of the rare-pair theorem

Let H have m positive edges, no isolates and degeneracy at most d. If
d^15 ≤ m^6 (log m)^11, then R(H₅,H) ≤ 2^40 m. The larger coefficient
trades for the larger logarithmic exponent. The flexible form in RareH5
also gives a bound with an explicit dependence on the constant in the
degeneracy constraint.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

variable [Fintype W]

theorem erdos_567_h5_eleven_fifteenths (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] {m : ℕ} (count : #H.edgeFinset = m) (mp : 0 < m)
    (active : ∀ x, ∃ y, H.Adj x y) (low : Degenerate H univ d)
    (lim : (d:ℝ)^15 ≤ (m:ℝ)^6*(log m)^11)
    (order : 2^40*m ≤ Fintype.card V) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  have e := (Nat.mul_le_mul_right m (show 73728 ≤ 2^40 by decide)).trans order
  apply erdos_567_h5_rare G H rfl (by omega) active (by omega) low
  have a : (1:ℝ) ≤ m := by exact_mod_cast mp
  have u : (m:ℝ) ≤ Fintype.card V := by exact_mod_cast (show m ≤ Fintype.card V by omega)
  have x : (2:ℝ)^40*m ≤ Fintype.card V := by exact_mod_cast order
  calc
    _ ≤ (2:ℝ)^240*((m:ℝ)^6*(log m)^11) := mul_le_mul_of_nonneg_left lim (by positivity)
    _ = ((2:ℝ)^40*m)^6*(log m)^11 := by rw [mul_pow,← pow_mul,mul_assoc]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) x 6)
      (pow_le_pow_left₀ (log_nonneg a) (log_le_log (one_pos.trans_le a) u) 11)
      (pow_nonneg (log_nonneg a) 11) (by positivity)

#print axioms erdos_567_h5_eleven_fifteenths
end Bounds567.Packing.Rare
