import ErdosGraph3.CubeChargeAll

/-!
# Polynomially many terms cost a bounded amount of total bias

With n available directions, keeping at most k−1 free bits in a
mask costs O(n⁻ᵏ) per term after averaging. Hence even A n^k
terms contribute only a bounded error to the sum of biases.
The masks can contain arbitrarily many positive and negative literals.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {d m N k : ℕ} {A : ℝ}

theorem fall_comparison {n : ℕ} (h : 2*k ≤ n) :
    (n : ℝ)^k ≤ 2^k * fall k n := by
  have t := mul_le_mul_of_nonneg_left (fall_lower h) (show (0 : ℝ) ≤ 2^k by positivity)
  rwa [← mul_pow,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at t

namespace Formula
variable (T : Formula V)

/-- Factor controlling the error for at most A n^k signed terms. -/
def cutoff (N m k : ℕ) (A : ℝ) : ℝ := penalty N m * fall k m * A * 2^k

theorem sparse_charge (h : 0 ≤ A) (t : k < m)
    (l : 2*k ≤ Fintype.card V) (u : m ≤ Fintype.card V)
    (b : (T.size : ℝ) ≤ A * (Fintype.card V : ℝ)^k) :
    penalty N m * adjusted k m (T.load k) univ ≤ cutoff N m k A := by
  have p := fall_nat_pos (t.trans_le u)
  have q := fall_nat_pos t
  have v := (T.load_le k).trans (b.trans
    (mul_le_mul_of_nonneg_left (fall_comparison l) h))
  rw [adjusted,card_univ]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v
    (div_nonneg q.le p.le)) (penalty_nn N m)).trans_eq ?_
  unfold cutoff
  field_simp

theorem many (f g : Rules V) (pn : 0 < N) (t : d+1 < m)
    (l : N * limit d N ≤ m) (u : m ≤ Fintype.card V)
    (a : ∀ J : Finset V, J.card = m → Fits d J g)
    (heavy : 12 * (Fintype.card V : ℝ) ≤ (N : ℝ) * (∑ i, bias f i))
    (close : penalty N m * (∑ i, err f (g + T.rule) i) ≤ Fintype.card V)
    (few : penalty N m * adjusted (d+1) m (T.load (d+1)) univ ≤ Fintype.card V) :
    Fintype.card V * (Fintype.card V - (1 : ℝ)) ≤
      (m - (1 : ℝ)) * penalty N m * pairs (sqRate f) univ := by
  have x := T.global_charge f pn t l u a
  have y : (Fintype.card V : ℝ) ≤ penalty N m * adjusted 1 m (pairs (sqRate f)) univ := by
    linarith only [heavy,close,few,x,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have w : (1 : ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  simp only [adjusted,fall,card_univ,Nat.cast_zero,sub_zero,one_mul] at y
  rw [div_mul_eq_mul_div,← mul_div_assoc] at y
  have v := (le_div_iff₀ (sub_pos.mpr w)).mp y
  linarith only [v]

end Formula

#print axioms Formula.sparse_charge
#print axioms Formula.many
end Bounds86
