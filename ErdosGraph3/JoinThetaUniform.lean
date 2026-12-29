import ErdosGraph3.JoinThetaPowers

/-!
# An integer power bound and a sharper real bound

For fixed t≥2 the leading coefficient of the upper bound
on edges is (t(t−1))^(1/5)/2. The integer inequality is
coarser but does not require any limiting operations.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {n m K D R T P Q : ℕ}

lemma below (h : (1:ℝ) ≤ K) {u : ℝ} (e : u ≤ 1) :
    (K:ℝ)^u ≤ K := by
  exact (Real.rpow_le_rpow_of_exponent_le h e).trans_eq (Real.rpow_one _)

theorem Moments.power (h : Moments n m K D R T P Q) (hk : 0 < K) (hn : 1 ≤ n) :
    m^5 ≤ (5*K+D)^5*n^8 := by
  have k : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from hk)
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have v := below k (by norm_num : (1:ℝ)/5 ≤ 1)
  have w := below k (by norm_num : (4:ℝ)/15 ≤ 1)
  have d : (D:ℝ)/(K:ℝ)^((1:ℝ)/5) ≤ D :=
    div_le_self (by positivity) (Real.one_le_rpow k (by norm_num))
  have g : (m:ℝ) ≤ (5*K+D : ℝ)*(n:ℝ)^((8:ℝ)/5) := by
    apply (h.explicit hk).trans
    have b := Real.rpow_le_rpow_of_exponent_le a (by norm_num : (22:ℝ)/15 ≤ 8/5)
    have c := Real.rpow_le_rpow_of_exponent_le a (by norm_num : (7:ℝ)/5 ≤ 8/5)
    calc
      _ ≤ (K:ℝ)*(n:ℝ)^((8:ℝ)/5) + 4*K*(n:ℝ)^((8:ℝ)/5) +
          D*(n:ℝ)^((8:ℝ)/5) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right v (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left w (by norm_num)) b
            (by positivity) (by positivity))) (mul_le_mul d c (by positivity) (by positivity))
      _ = _ := by ring
  have l := pow_le_pow_left₀ (by positivity) g 5
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (8:ℝ)/5*(↑(5:ℕ):ℝ) = 8 by norm_num,
    show (8:ℝ) = ↑(8:ℕ) by norm_num,Real.rpow_natCast] at l
  exact_mod_cast l

lemma coeff_pos {t : ℕ} (ht : 2 ≤ t) : 0 < coeff t := Nat.mul_pos (by omega) (by omega)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {t k : ℕ}

theorem cone_free (ht : 2 ≤ t) (free : ¬cone t k ⊑ G) :
    2*(G.edgeSet.ncard:ℝ) ≤
      (coeff t:ℝ)^((1:ℝ)/5)*(Fintype.card V:ℝ)^((8:ℝ)/5) +
      4*(coeff t:ℝ)^((4:ℝ)/15)*(Fintype.card V:ℝ)^((22:ℝ)/15) +
      ((linear t k:ℝ)/(coeff t:ℝ)^((1:ℝ)/5))*(Fintype.card V:ℝ)^((7:ℝ)/5) := by
  have h := (moments (by omega : 0 < t) free).explicit (coeff_pos ht)
  rwa [Nat.cast_mul,Nat.cast_ofNat] at h

#print axioms Moments.power
#print axioms cone_free
end Bounds766.Join
