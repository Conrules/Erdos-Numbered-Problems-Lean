import ErdosGraph3.CubeThinSet
import ErdosGraph3.CubeWindowDescent

/-!
# Many pairs of directions must violate the window bound

The weighted independent-set estimate costs one factor of the
dimension limit. Any positive excess of 12/N in mean bias forces
a positive proportion of expensive pairs, independently of the
ambient dimension.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

variable {V : Type*} [LinearOrder V] [Fintype V] {I J : Finset V}
  {N : ℕ} {f : Rules V} {w : V → V → ℝ}

def size (N : ℕ) := N * (2*depthLimit N)

theorem need_pos (p : 0 < N) (d : ℕ) : 0 < need N d := by
  cases d with
  | zero => exact Nat.one_pos
  | succ d => rw [need]; positivity

theorem size_ge (p : 0 < N) : 2 ≤ size N :=
  (show 2 ≤ 2*depthLimit N from Nat.le_mul_of_pos_right _ (need_pos p _)).trans
    (Nat.le_mul_of_pos_left _ p)

omit [LinearOrder V] in
theorem many_rich (I : Finset V) (f : Rules V) (N : ℕ)
    (u : 12*(I.card : ℝ) ≤ N * (∑ i ∈ I, bias f i)) :
    ∃ J ⊆ I, Rich N J f ∧ I.card ≤ N * J.card := by
  let q (i : V) := 11 ≤ (N : ℝ)*bias f i
  have a (i : V) : (N : ℝ) * bias f i ≤ 11 + (N : ℝ) * (if q i then 1 else 0) := by
    by_cases t : q i
    · rw [if_pos t,mul_one]
      linarith [mul_le_mul_of_nonneg_left (bias_le f i) (Nat.cast_nonneg (α := ℝ) N)]
    · rw [if_neg t,mul_zero,add_zero]
      exact le_of_not_ge t
  have b := sum_le_sum (s := I) fun i _ => a i
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at b
  refine ⟨I.filter q,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  exact_mod_cast (show (I.card : ℝ) ≤ N * ((I.filter q).card : ℝ) by linarith only [b,u])

def Budget (N : ℕ) (I : Finset V) (f : Rules V) (w : V → V → ℝ) :=
  ∀ J ⊆ I, ThinSet.Light w J → Small N J f

def Bounded (N R : ℕ) (I : Finset V) (f : Rules V) (w : V → V → ℝ) :=
  ∀ J ⊆ I, Rich N J f → ThinSet.Light w J → J.card ≤ R

theorem Budget.bounded (q : Budget N I f w) (p : 0 < N) (b : Blind I f) :
    Bounded N (depthLimit N) I f w :=
  fun J s r t => (sparse p (fun i hi => b i (s hi)) (q J s t) r).le

omit [LinearOrder V] in
theorem Bounded.many {R : ℕ} (q : Bounded N R I f w) (p : 0 < N)
    (h : ∀ i j, 0 ≤ w i j) (l : N * (2*R) ≤ I.card)
    (u : 12*(I.card : ℝ) ≤ N * (∑ i ∈ I, bias f i)) :
    (I.card : ℝ)^2 ≤ 4 * (N : ℝ)^2 * R * pairs w I := by
  obtain ⟨J,t,r,c⟩ := many_rich I f N u
  have a : 2*R ≤ J.card := Nat.le_of_mul_le_mul_left (l.trans c) p
  have v (K : Finset V) (s : K ⊆ J) (y : ThinSet.Light w K) : K.card ≤ R :=
    q K (s.trans t) (r.restrict s) y
  have z := ThinSet.many h v a
  have e : pairs w J ≤ pairs w I := by
    refine (sum_le_sum (s := J) (fun i _ => sum_le_sum_of_subset_of_nonneg
      (f := w i) t (fun j _ _ => h i j))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg t (fun i _ _ => sum_nonneg fun j _ => h i j)
  have x : (I.card : ℝ) ≤ N * (J.card : ℝ) := by exact_mod_cast c
  have y := z.trans (mul_le_mul_of_nonneg_left e (by positivity))
  refine (pow_le_pow_left₀ (by positivity) x 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left y (sq_nonneg (N : ℝ))).trans_eq (by ring)

theorem Control.budget (h : Control I f (fun i j => 1 / (N : ℝ)^2 + w i j))
    (p : 0 < N) (nn : ∀ i j, 0 ≤ w i j) :
    Budget N I f (fun i j => (N : ℝ)^2 * w i j) := by
  intro J t a K s L u d i hi j hj
  have b := a i (s hi) j (u hj) (d i hi j hj).ne
  refine (h K (s.trans t) L (u.trans t) d i hi j hj).trans ?_
  have v : w i j ≤ 1 / (N : ℝ)^2 := by
    rw [le_div_iff₀' (by positivity)]
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (nn j i))).trans b
  exact (add_le_add le_rfl v).trans_eq (by ring)

end Window

#print axioms Window.many_rich
#print axioms Window.Bounded.many
#print axioms Window.Control.budget
end Bounds86
