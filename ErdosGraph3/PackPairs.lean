import ErdosGraph3.PackRange
import ErdosGraph3.PackWalks

/-!
# Packing with a uniform pair bound

Eliminate the auxiliary moment parameter J. The degree hypothesis alone
pays for the all-sites test when 64r⁵ ≤ p.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y : W} {f : W → V} {w : W → V → ℝ}

variable {X p r k : ℝ}

theorem pack_pairs (h : Range X p r d)
    (sz : (#B:ℝ) = n) (np : 0 < n) (upper : n ≤ X) (dp : 0 < D)
    (red : ∀ v ∈ B, (deg G B v : ℝ) ≤ D)
    (maxdeg : p*D ≤ 8*n) (spread : 64*r^5 ≤ p)
    (kp : 0 ≤ k) (pair_budget : p*r^5*(1+k) ≤ n)
    (pairs : ∀ v ∈ B, ∀ z ∈ B, z ≠ v → (deg G (near G B v) z : ℝ) ≤ k)
    (space : 4*(#T:ℝ)*r ≤ n) (low : Degenerate H T d) : Fits H G T B := by
  have pp := h.pp
  have rp := h.rp
  let J := n/(p*r^5)
  have f : 0 < p*r^5 := by positivity
  have cap : 1+k ≤ J := by rw [show J = n/(p*r^5) from rfl,le_div_iff₀ f,mul_comm]; exact pair_budget
  have sq : D^2 ≤ n*J := by
    apply le_of_mul_le_mul_left _ pp
    unfold J
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ f]
    have e := pow_le_pow_left₀ (mul_pos pp dp).le maxdeg 2
    have a := mul_le_mul_of_nonneg_left spread (by positivity : 0 ≤ p^2*D^2)
    linarith only [a,mul_le_mul_of_nonneg_left e pp.le]
  have host := host_of_pairs sz np dp red sq kp cap pairs
  exact pack_range h host upper maxdeg (by unfold J; rw [mul_div_cancel₀ _ f.ne']) space low

#print axioms pack_pairs
end Bounds567.Packing
