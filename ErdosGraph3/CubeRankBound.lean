import ErdosGraph3.CubePairPredict

/-!
# Averaging the parity-query bound with exceptional pairs

In dimension m = N(((N⁴+1)^r+1)^⌈N/2⌉+1), excess above 6/N in
the mean bias forces at least one violating pair of directions.
Averaging over m-subsets gives a positive proportion of violations
in every larger dimension once the excess reaches 7/N.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}
  {N r m : ℕ} {f : Rules V} {w : V → V → ℝ}

def querySize (N r : ℕ) := N * (peelLimit N r+1)

theorem querySize_ge (n : 0 < N) (r : ℕ) : 2 ≤ querySize N r := by
  have a : 0 < peelLimit N r := by unfold peelLimit; positivity
  exact le_trans (show 2 ≤ peelLimit N r + 1 by omega) (Nat.le_mul_of_pos_left _ n)

def PairAllowance (N r : ℕ) (I : Finset V) (f : Rules V) (w : V → V → ℝ) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → w i j ≤ 1 → ∃ L, LowCross N (2^r) f i j L

theorem PairAllowance.local (h : PairAllowance N r I f w) (n : 0 < N)
    (l : querySize N r ≤ I.card) (a : ∀ i j, 0 ≤ w i j) :
    (N : ℝ) * (∑ i ∈ I, bias f i) ≤
      6*I.card + (N : ℝ)*I.card*pairs w I := by
  by_cases t : ∀ i ∈ I, ∀ j ∈ I, i < j → w i j ≤ 1
  · have b : Separated N r I f := fun i hi j hj lt => h i hi j hj lt (t i hi j hj lt)
    have y : 0 ≤ pairs w I := sum_nonneg fun _ _ => sum_nonneg fun _ _ => a _ _
    exact (b.bound n l).trans (le_add_of_nonneg_right (by positivity))
  · push Not at t
    obtain ⟨i,hi,j,hj,_,v⟩ := t
    have c : 1 ≤ pairs w I := v.le.trans ((single_le_sum (s := I) (fun k _ => a i k) hj).trans
      (single_le_sum (s := I) (fun b _ => sum_nonneg (s := I) fun k _ => a b k) hi))
    have b := sum_le_sum (s := I) (fun i _ => bias_le f i)
    rw [sum_const,nsmul_eq_mul,mul_one] at b
    exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans
      ((le_mul_of_one_le_right (by positivity) c).trans (le_add_of_nonneg_left (by positivity)))

theorem PairAllowance.total (h : PairAllowance N r I f w) (n : 0 < N)
    (s : querySize N r ≤ m) (u : m ≤ I.card) (a : ∀ i j, 0 ≤ w i j)
    (z : ∀ i, w i i = 0) :
    (I.card - (1 : ℝ)) * ((N : ℝ) * (∑ i ∈ I, bias f i) - 6*I.card) ≤
      (m - (1 : ℝ)) * ((N : ℝ)*m) * pairs w I := by
  let b (i : V) := (N : ℝ)*bias f i - 6
  let d (i j : V) := ((N : ℝ)*m)*w i j
  have e (J : Finset V) :
      (∑ i ∈ J, b i) = (N : ℝ) * (∑ i ∈ J, bias f i) - 6*J.card := by
    simp only [b,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm (6 : ℝ)]
  have v (J : Finset V) : pairs d J = ((N : ℝ)*m)*pairs w J := by
    simp only [pairs,d,mul_sum]
  have y (J : Finset V) (t : J ⊆ I) (c : J.card = m) :
      (∑ i ∈ J, b i) ≤ pairs d J := by
    have g : PairAllowance N r J f w := fun i hi j hj => h i (t hi) j (t hj)
    rw [e,v,← c]
    exact sub_le_iff_le_add'.mpr (g.local n (s.trans_eq c.symm) a)
  have x := average_pairs b (q := d) (fun i => by simp [d,z])
    ((querySize_ge n r).trans s) u y
  rwa [e,v,← mul_assoc ((m : ℝ)-1)] at x

theorem PairAllowance.many (h : PairAllowance N r I f w) (n : 0 < N)
    (s : querySize N r ≤ m) (u : m ≤ I.card) (a : ∀ i j, 0 ≤ w i j)
    (z : ∀ i, w i i = 0)
    (heavy : (7 : ℝ)*I.card ≤ (N : ℝ) * (∑ i ∈ I, bias f i)) :
    I.card * (I.card - (1 : ℝ)) ≤ (m - (1 : ℝ)) * ((N : ℝ)*m) * pairs w I := by
  have p : (1 : ℝ) ≤ I.card := by
    have t := ((querySize_ge n r).trans s).trans u
    exact_mod_cast (show 1 ≤ I.card by omega)
  refine le_trans ?_ (h.total n s u a z)
  rw [mul_comm (I.card : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [heavy]) (sub_nonneg.mpr p)

#print axioms PairAllowance.total
#print axioms PairAllowance.many
end Bounds86
