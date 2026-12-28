import ErdosGraph3.CubeDenseCount

/-!
# Integer rounding and all equality conditions

The best integer lower bound for the second moment at a fixed
mean is attained on consecutive integers. Together with the
face identity this gives an exact decomposition into a degree
term and a face term. Both vanish precisely in the stated cases.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {n m a : ℕ} {f : Rules (Fin n)} {H : Graph n}

def excess (a d : ℕ) := ((d:ℝ)-a)*(d-a-1 : ℝ)

theorem excess_nn (a d : ℕ) : 0 ≤ excess a d := by
  rcases le_or_gt d a with h|h
  · have u : (d:ℝ) ≤ a := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have u : (a:ℝ)+1 ≤ d := by exact_mod_cast h
  exact mul_nonneg (by linarith) (by linarith)

theorem excess_zero (a d : ℕ) : excess a d = 0 ↔ d = a ∨ d = a+1 := by
  rw [excess,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_iff_eq_add',Nat.cast_inj]
  constructor
  · rintro (h|h)
    · exact .inl h
    · right
      exact_mod_cast h
  rintro (h|h)
  · exact .inl h
  · right
    exact_mod_cast h

def rounded (a : ℕ) (f : Rules (Fin n)) := ∀ x, holes f x = a ∨ holes f x = a+1

def waste (a : ℕ) (f : Rules (Fin n)) :=
  (uniform (Fin n)).E fun x => excess a (holes f x)

theorem zero_mean {p : Finset (Fin n) → ℝ} (u : ∀ x, 0 ≤ p x) :
    (uniform (Fin n)).E p = 0 ↔ ∀ x, p x = 0 := by
  rw [← mul_eq_zero_iff_left (by positivity : (2 : ℝ)^n ≠ 0),scale_mean]
  simpa only [mem_univ,forall_true_left] using
    (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => u i))

theorem waste_nn (a : ℕ) (f : Rules (Fin n)) : 0 ≤ waste a f :=
  (uniform _).nnE fun _ => excess_nn _ _

theorem waste_zero : waste a f = 0 ↔ rounded a f := by
  unfold waste rounded
  rw [zero_mean (fun _ => excess_nn _ _)]
  simp only [excess_zero]

theorem waste_eq (a : ℕ) (f : Rules (Fin n)) :
    waste a f = second f - (2*a+1)*mean f + a*(a+1 : ℝ) := by
  have e (d : ℕ) : excess a d = (d:ℝ)^2 - (2*a+1)*d + a*(a+1 : ℝ) := by
    unfold excess
    ring
  simp only [waste,e,(uniform _).add,(uniform _).sub,(uniform _).left,
    (uniform _).const,second,mean]

theorem residue_sum_nn (f : Rules (Fin n)) : 0 ≤ pairs (residue f) univ :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => residue_nn f i j

theorem residue_sum_zero : pairs (residue f) univ = 0 ↔ Tight f := by
  constructor
  · intro e i j
    have g := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun a _ => sum_nonneg (s := univ) fun b _ => residue_nn f a b)).mp e i (mem_univ _)
    have t := (sum_eq_zero_iff_of_nonneg (s := univ) (fun b _ => residue_nn f i b)).mp g j
      (mem_univ _)
    rw [residue,div_eq_zero_iff] at t
    exact (zero_mean (gap_nn f i j)).mp (t.resolve_right (by norm_num))
  intro h
  simp only [pairs,h.zero,sum_const_zero]

def slope (n a : ℕ) : ℝ := 4*(n:ℝ)-6*a-4

def bound (n a : ℕ) (r : ℝ) := (n:ℝ)*(n-1) - slope n a * r - 3*a*(a+1 : ℝ)

theorem gap_formula (b : Blind univ f) (a : ℕ) (r : ℝ) :
    8*pairs (sqRate f) univ = bound n a r +
      slope n a * (r - mean f) + 3*waste a f + pairs (residue f) univ := by
  rw [count b,waste_eq,bound,slope]
  ring

end Dense

#print axioms Dense.excess_zero
#print axioms Dense.waste_zero
#print axioms Dense.residue_sum_zero
#print axioms Dense.gap_formula
end Bounds86
