import ErdosGraph3.CubeEstimate
import ErdosGraph3.CubeAveraging

/-!
# A local approximation theorem with a square-count remainder

Reference rules may be different on different sets of m axes.
The coefficient threshold may be applied after fixing the exterior
bits, so the original rules can have arbitrary dependence on those
bits. We retain the exact averaging factor for the square count.
The error allowance E is charged once per direction.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V} {f g : Rules V}
  {m N d : ℕ} {E : V → ℝ}

def penalty (N m : ℕ) : ℝ := (N : ℝ) * m * 2^m

theorem penalty_nn (N m : ℕ) : 0 ≤ penalty N m := by unfold penalty; positivity

def Approximable (d m : ℕ) (I : Finset V) (f : Rules V) (E : V → ℝ) : Prop :=
  ∀ J ⊆ I, J.card = m → ∃ g : Rules V, Fits d J g ∧
    (∑ i ∈ J, err f g i) ≤ ∑ i ∈ J, E i

theorem local_to_global (pn : 0 < N) (pm : 2 ≤ m)
    (l : N * limit d N ≤ m) (u : m ≤ I.card) (r : Approximable d m I f E) :
    (I.card - (1 : ℝ)) * ((N : ℝ) * (∑ i ∈ I, bias f i) - 8 * I.card -
      penalty N m * (∑ i ∈ I, E i)) ≤
      (m - (1 : ℝ)) * penalty N m * pairs (sqRate f) I := by
  let b (i : V) := (N : ℝ) * bias f i - 8 - penalty N m * E i
  let q (i j : V) := penalty N m * sqRate f i j
  have ev (J : Finset V) : ∑ i ∈ J, b i =
      (N : ℝ) * (∑ i ∈ J, bias f i) - 8 * J.card - penalty N m * (∑ i ∈ J, E i) := by
    simp only [b,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    ring
  have eq (J : Finset V) : pairs q J = penalty N m * pairs (sqRate f) J := by
    simp only [q,pairs,mul_sum]
  have step (J : Finset V) (t : J ⊆ I) (c : J.card = m) :
      (∑ i ∈ J, b i) ≤ pairs q J := by
    obtain ⟨g,h,e⟩ := r J t c
    have a := face_stability pn h (l.trans_eq c.symm) f
    rw [c] at a
    rw [ev,eq,c]
    change (N : ℝ) * (∑ i ∈ J, bias f i) ≤ 8 * m +
      penalty N m * ((∑ i ∈ J, err f g i) + pairs (sqRate f) J) at a
    linarith only [a,mul_le_mul_of_nonneg_left e (penalty_nn N m)]
  have t := average_pairs b (q := q) (fun i => by simp [q]) pm u step
  rw [ev,eq,← mul_assoc] at t
  exact t

theorem stability (pn : 0 < N) (pm : 2 ≤ m)
    (l : N * limit d N ≤ m) (u : m ≤ I.card)
    (h : ∀ J ⊆ I, J.card = m → Fits d J g) (f : Rules V) :
    (I.card - (1 : ℝ)) * ((N : ℝ) * (∑ i ∈ I, bias f i) - 8 * I.card -
      penalty N m * (∑ i ∈ I, err f g i)) ≤
      (m - (1 : ℝ)) * penalty N m * pairs (sqRate f) I :=
  local_to_global pn pm l u (fun J j c => ⟨g,h J j c,le_rfl⟩)

theorem force_squares (pn : 0 < N) (pm : 2 ≤ m) (l : N * limit d N ≤ m)
    (u : m ≤ I.card) (r : Approximable d m I f E)
    (heavy : 10 * (I.card : ℝ) ≤ (N : ℝ) * (∑ i ∈ I, bias f i))
    (close : penalty N m * (∑ i ∈ I, E i) ≤ I.card) :
    I.card * (I.card - (1 : ℝ)) ≤
      (m - (1 : ℝ)) * penalty N m * pairs (sqRate f) I := by
  have p : (1 : ℝ) ≤ I.card := by exact_mod_cast (show 1 ≤ I.card by omega)
  refine le_trans ?_ (local_to_global pn pm l u r)
  rw [mul_comm (I.card : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [heavy,close]) (sub_nonneg.mpr p)

#print axioms local_to_global
#print axioms stability
#print axioms force_squares
end Bounds86
