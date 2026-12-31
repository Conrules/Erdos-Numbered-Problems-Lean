import ErdosGraph3.EvenPolarityCost

/-!
# Coefficient one for infinitely many palettes

Use fields of order 2^(2n+1). Keep the q² crossing colours
and add a palette of size o(q²) for every part at once.
The result gives each coefficient below one infinitely often,
with no claim of an upper bound of that size.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

open Filter Real
open scoped Topology
variable {a b c x y : ℝ}

variable {ε : ℝ}

theorem ScaleFamily.subsequence (h : ScaleFamily d m) (z : 2 ≤ d) (u : 0 < m)
    (g : ∃ᶠ q : ℕ in atTop, Expand d m q) (w : c < 1) :
    ∃ᶠ k : ℕ in atTop, c*(k:ℝ)^((power m)⁻¹) < (ramsey d k:ℝ) := by
  obtain ⟨x,y,j⟩ := exists_between (max_lt w zero_lt_one)
  obtain ⟨l,s⟩ := max_lt_iff.mp y
  have v := (power_limit u).eventually (h.leftover z u (residual u s j))
  apply frequently_atTop.mpr
  intro N
  obtain ⟨q,b,f,t⟩ := (g.and_eventually (v.and ((power_limit u).eventually
    (eventually_ge_atTop N)))).exists
  obtain ⟨k,r,e⟩ := f
  refine ⟨q^m+k,by omega,?_⟩
  have a := pay u s e
  have i := (b k r).lt z
  exact (mul_le_mul_of_nonneg_right l.le (by positivity)).trans_lt
    (a.trans_lt (by exact_mod_cast i))

theorem odd_powers {p : ℕ} (b : 2 ≤ p) {T : ℕ → Prop} (h : ∀ n : ℕ, T (p^(2*n+1))) :
    ∃ᶠ q in atTop, T q := by
  apply frequently_atTop.mpr
  intro n
  refine ⟨p^(2*n+1),?_,h n⟩
  exact (Nat.lt_two_pow_self : n < 2^n).le.trans
    ((Nat.pow_le_pow_left b n).trans (Nat.pow_le_pow_right (by omega : 0 < p) (by omega)))

theorem six_often (w : c < 1) :
    ∃ᶠ k : ℕ in atTop, c*(k:ℝ)^((3:ℝ)/2) < (ramsey 3 k:ℝ) := by
  rw [show (3:ℝ)/2 = (power 2)⁻¹ by norm_num [power]]
  exact six_family.subsequence (by decide) (by decide)
    (odd_powers le_rfl Suzuki.expand) w

#print axioms ScaleFamily.subsequence
#print axioms odd_powers
#print axioms six_often
end Bounds555
