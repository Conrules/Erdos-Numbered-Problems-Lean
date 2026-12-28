import ErdosGraph3.CubeRateOffset

/-!
# The two moments of a sampled cube

For a fresh m-coordinate rule the expected edge density is
unchanged. Its expected square probability with replacement
is (1−1/m) times the old value plus 1/m times the edge density.
There are only m coincident pairs to correct.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rate

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

def density (f : Rules (Fin n)) := mass f / n
def value (f : Rules (Fin n)) := area f / (n:ℝ)^2

theorem density_eq (hn : 0 < n) (f : Rules (Fin n)) : density f * n = mass f :=
  div_mul_cancel₀ _ (by positivity)

theorem value_eq (hn : 0 < n) (f : Rules (Fin n)) : value f * n^2 = area f :=
  div_mul_cancel₀ _ (by positivity)

theorem density_le (f : Rules (Fin n)) : density f ≤ 1 := by
  by_cases e : n = 0
  · simp [density,e]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (by simpa using max_mass f)

theorem value_nn (f : Rules (Fin n)) : 0 ≤ value f :=
  div_nonneg (area_nn _) (sq_nonneg _)

variable [NeZero n]

theorem edge_average (f : Rules (Fin n)) : (flat _).E (present f) = density f := by
  simp only [Bounds934.Law.E,flat,Fintype.card_fin,← mul_sum,density,mass,div_eq_mul_inv]
  exact mul_comm _ _

theorem pair_average (f : Rules (Fin n)) : (flat _).J (whole f) = value f := by
  simp only [Bounds934.Law.J,Bounds934.Law.E,flat,Fintype.card_fin,← mul_sum,value,area,
    pairs,div_eq_mul_inv]
  ring

theorem sampled_edge (m : ℕ) (f : Rules (Fin n)) :
    (flat (Fin m → Fin n)).E (fun a => (uniform _).E (fun y => mass (pull f a y))) =
      m * density f := by
  simp only [mass_pull]
  rw [average_sum (flat (Fin m → Fin n)) (fun (i : Fin m) a => present f (a i))]
  simp only [single _ (present f),edge_average,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem sampled_pair (b : Blind univ f) (i j : Fin m) :
    (flat (Fin m → Fin n)).E (fun a => whole f (a i) (a j)) =
      (if i = j then density f - value f else 0) + value f := by
  by_cases h : i = j
  · subst j
    simp only [whole_self b,single _ (present f),edge_average,if_true,sub_add_cancel]
  rw [if_neg h,zero_add,two h (whole f),pair_average]

theorem sampled_area (m : ℕ) (b : Blind univ f) :
    (flat (Fin m → Fin n)).E (fun a => (uniform _).E (fun y => area (pull f a y))) =
      m * density f + m*((m:ℝ)-1) * value f := by
  simp only [area_pull]
  rw [average_sum (flat (Fin m → Fin n)) (fun (i : Fin m) a => ∑ j, whole f (a i) (a j))]
  have u (i : Fin m) : (flat (Fin m → Fin n)).E (fun a => ∑ j, whole f (a i) (a j)) =
      ∑ j, ((if i = j then density f - value f else 0) + value f) := by
    rw [average_sum (flat (Fin m → Fin n)) (fun (j : Fin m) a => whole f (a i) (a j))]
    exact sum_congr rfl fun _ _ => sampled_pair b _ _
  simp only [u,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin]
  ring

end Rate

#print axioms Rate.edge_average
#print axioms Rate.pair_average
#print axioms Rate.sampled_edge
#print axioms Rate.sampled_area
end Bounds86
