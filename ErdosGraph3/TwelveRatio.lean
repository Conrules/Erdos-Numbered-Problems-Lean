import ErdosGraph3.TwelveDensity

/-!
# Comparing density scales over the integers

At rational density ρ=p/b in (0,1], testing sets of size at
least ρ² d / 1760 suffices. This includes the hypothesis at
scale ρ⁵ d / 10⁶ by monotonicity. The thresholds and all the
inequalities can be read over the natural numbers.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d m p b a : ℕ}


theorem factor_upper (hm : 0 < m) : factor m ≤ 440*m^3 := by
  have h₁ : m ≤ m^3 := by simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 3)
  have h₂ : m^2 ≤ m^3 := Nat.pow_le_pow_right hm (by decide)
  unfold factor
  omega

theorem test_bound (hm : 0 < m) (d : ℕ) : d ≤ 440*m^2*testSize m d := by
  have hh := (unit_bounds m d).1.trans (Nat.mul_le_mul_right _ (factor_upper hm))
  unfold testSize
  linarith only [hh]

theorem ratio_bounds (hp : 0 < p) (hb : p ≤ b) :
    b ≤ (b/p+1)*p ∧ (b/p+1)*p ≤ 2*b := by
  have h₁ := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (b/p))
  have h₂ := Nat.div_mul_le_self b p
  rw [Nat.succ_mul] at h₁
  rw [add_mul,one_mul]
  omega

theorem rational_test (hp : 0 < p) (hb : p ≤ b) {n : ℕ}
    (hn : testSize (b/p+1) d ≤ n) : p^2*d ≤ 1760*b^2*n := by
  have h₁ := (test_bound (Nat.succ_pos (b/p)) d).trans (Nat.mul_le_mul_left _ hn)
  have h₂ := Nat.pow_le_pow_left (ratio_bounds hp hb).2 2
  linarith only [Nat.mul_le_mul_left (p^2) h₁,Nat.mul_le_mul_right n h₂]

def DensityAt (c : V → V → I) (U : I → Finset V) (p b scale volume : ℕ) : Prop :=
  ∀ i j, ∀ X ⊆ U i, ∀ Y ⊆ U j, Disjoint X Y → volume ≤ scale*#X →
    volume ≤ scale*#Y → p*(#X*#Y) ≤ b*#(arcs X Y (edge c (L i j)))

omit [Fintype V] in
theorem rational_spread (hp : 0 < p) (hb : p ≤ b)
    (h : DensityAt c U p b (1760*b^2) (p^2*d)) :
    Spread c U (b/p+1) (testSize (b/p+1) d) := by
  intro i j X hX Y hY hd hx hy
  have hh := h i j X hX Y hY hd (rational_test hp hb hx) (rational_test hp hb hy)
  have hu := hh.trans (Nat.mul_le_mul_right _ (ratio_bounds hp hb).1)
  rw [mul_comm (b/p+1) p,mul_assoc] at hu
  exact Nat.le_of_mul_le_mul_left hu hp

omit [Fintype V] in
theorem fifth_to_square (hb : p ≤ b)
    (h : DensityAt c U p b (10^6*b^5) (p^5*d)) :
    DensityAt c U p b (1760*b^2) (p^2*d) := by
  have mono (n : ℕ) (hn : p^2*d ≤ 1760*b^2*n) : p^5*d ≤ 10^6*b^5*n := by
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hb 3) hn
    linarith only [hh,Nat.zero_le (b^5*n)]
  exact fun i j X hX Y hY hd hx hy =>
    h i j X hX Y hY hd (mono _ hx) (mono _ hy)

theorem rational_lower [Nonempty V] (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (ht : 2*shortage U d ≤ d)
    (hp : 0 < p) (hb : p ≤ b) (ha : 0 < a)
    (hd : densityThreshold (b/p+1) a ≤ d)
    (h : DensityAt c U p b (1760*b^2) (p^2*d)) :
    (110*42^3+1)*a*d^6 ≤ 42^3*(a*number c + d^6) :=
  density_lower hc hu ht (Nat.succ_pos _) ha hd (rational_spread hp hb h)

#print axioms rational_spread
#print axioms fifth_to_square
#print axioms rational_lower
end Bounds811.Twelve
