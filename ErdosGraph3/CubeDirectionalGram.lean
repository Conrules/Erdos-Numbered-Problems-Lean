import ErdosGraph3.CubeFoldExamples

/-!
# Directional inner products of signs

The inner product of two distinct directional signs is
the probability of a monochromatic square minus the
probability of an alternating square. A diagonal entry
is one.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Directional

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {g : Rules (Fin n)} {H : Graph n}
  {w : Fin n → ℝ}

def inner (g : Rules (Fin n)) (i j : Fin n) :=
  (uniform _).E fun x => sign (g i x)*sign (g j x)

def faces (g : Rules (Fin n)) (i j : Fin n) :=
  if i = j then (0:ℝ) else whole g i j + whole (other g) i j

theorem inner_eq (g : Rules (Fin n)) (i j : Fin n) :
    inner g i j = 4*adjacent g i j - 2*present g i - 2*present g j + 1 := by
  have a (x) : sign (g i x)*sign (g j x) =
      4*(edge g i x*edge g j x)-2*edge g i x-2*edge g j x+1 := by
    by_cases h : g i x = 1 <;> by_cases e : g j x = 1 <;> norm_num [sign,edge,ind,h,e]
  simp only [inner,a,(uniform _).add,(uniform _).sub,(uniform _).left,(uniform _).const,
    adjacent,present]

theorem diagonal (g : Rules (Fin n)) (i : Fin n) : inner g i i = 1 := by
  apply constant_mean
  intro x
  by_cases u : g i x = 1 <;> norm_num [sign,u]

theorem gram (b : Blind univ g) (i j : Fin n) :
    inner g i j ≤ (if i = j then 1 else 0) + faces g i j := by
  by_cases e : i = j
  · subst j
    simp [faces,diagonal]
  have t : 0 ≤ alternates g i j := by
    unfold alternates prob
    exact (uniform _).nnE fun _ => ind_nn _
  rw [faces,if_neg e,if_neg e,inner_eq]
  linarith only [pair_identity b i j,t]

theorem faces_nn (g : Rules (Fin n)) (i j : Fin n) : 0 ≤ faces g i j := by
  unfold faces
  split
  · exact le_rfl
  unfold whole prob
  exact add_nonneg ((uniform _).nnE fun _ => ind_nn _) ((uniform _).nnE fun _ => ind_nn _)

theorem faces_total (b : Blind univ g) :
    (n:ℝ) + pairs (faces g) univ = area g + area (other g) := by
  have d (i : Fin n) : present g i + present (other g) i = 1 := by
    rw [present,present,← (uniform _).add]
    apply constant_mean
    intro x
    by_cases a : g i x = 1 <;> norm_num [edge,ind,a]
  have s (i j) : whole g i j + whole (other g) i j =
      (if i = j then 1 else 0) + faces g i j := by
    by_cases e : i = j
    · subst j; simp [faces,whole_self b,whole_self (other_blind b),d]
    simp [faces,e]
  simp only [area,pairs,← sum_add_distrib,s]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

end Directional

#print axioms Directional.inner_eq
#print axioms Directional.gram
#print axioms Directional.faces_nn
#print axioms Directional.faces_total
end Bounds86
