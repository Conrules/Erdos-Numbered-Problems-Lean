import ErdosGraph3.CubeDenseMoment

/-!
# Counting squares by missing degrees and the local slack

Write d for the missing degree, measured at a uniform vertex.
Eight times the number of squares per vertex equals
n(n-1) - (4n-1) E d + 3 E d² plus the sum of the face residues.
The identity applies to arbitrary subgraphs of the cube.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {n m a : ℕ} {f : Rules (Fin n)} {H : Graph n}

def holes (f : Rules (Fin n)) (x : Finset (Fin n)) :=
  (univ.filter fun i => f i x ≠ 1).card

def mean (f : Rules (Fin n)) := (uniform (Fin n)).E fun x => (holes f x : ℝ)

def second (f : Rules (Fin n)) := (uniform (Fin n)).E fun x => (holes f x : ℝ)^2

theorem missing (f : Rules (Fin n)) (x : Finset (Fin n)) :
    (∑ i, edge f i x) = (n : ℝ) - holes f x := by
  have e (i : Fin n) : edge f i x = 1 - (if f i x ≠ 1 then 1 else 0) := by
    by_cases h : f i x = 1 <;> simp [edge,ind,h]
  simp only [e,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,Fintype.card_fin,holes]

theorem presence (f : Rules (Fin n)) :
    ∑ i, present f i = (n:ℝ) - mean f := by
  unfold present mean
  rw [← mean_sum univ (edge f)]
  simp only [missing,(uniform _).sub,(uniform _).const]

theorem wedges (f : Rules (Fin n)) :
    pairs (adjacent f) univ = (n:ℝ)^2 - 2*n*mean f + second f := by
  have u (i : Fin n) : (∑ j, adjacent f i j) =
      (uniform _).E (fun x => ∑ j, edge f i x * edge f j x) :=
    (mean_sum _ (fun j x => edge f i x * edge f j x)).symm
  unfold pairs
  simp only [u]
  rw [← mean_sum univ (fun i x => ∑ j, edge f i x * edge f j x)]
  have v (x : Finset (Fin n)) :
      (∑ i, ∑ j, edge f i x * edge f j x) =
        (n:ℝ)^2 - 2*n*(holes f x : ℝ) + (holes f x : ℝ)^2 := by
    simp only [← mul_sum,← sum_mul,missing]
    ring
  simp only [v,(uniform _).add,(uniform _).sub,(uniform _).left,(uniform _).const,mean,second]

theorem square_sum (b : Blind univ f) :
    8 * pairs (sqRate f) univ + (n-mean f) = pairs (whole f) univ := by
  unfold pairs
  simp only [whole_eq b,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,presence]
  rw [sum_comm (f := fun i j => sqRate f j i)]
  ring

theorem faces (b : Blind univ f) :
    pairs (whole f) univ =
      3 * pairs (adjacent f) univ - 2*n*(n-mean f) + pairs (residue f) univ := by
  unfold pairs
  simp only [face_mean b,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,presence]
  ring

theorem count (b : Blind univ f) :
    8 * pairs (sqRate f) univ =
      (n:ℝ)*(n-1) - (4*n-1)*mean f + 3*second f + pairs (residue f) univ := by
  have w := faces b
  rw [wedges] at w
  linarith only [w,square_sum b]

theorem edge_count (h : H ≤ cube n) :
    2 * (H.edgeSet.ncard : ℝ) = (2:ℝ)^n * (n - mean (edgeRule H)) := by
  have t (x : Finset (Fin n)) :
      (∑ i, edge (edgeRule H) i x) = (H.degree (vec n x) : ℝ) := by
    have e (i : Fin n) : edge (edgeRule H) i x =
        if edgeRule H i x = 1 then 1 else 0 := by
      by_cases a : edgeRule H i x = 1 <;> simp [edge,ind,a]
    simp only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one,direction_card h]
  rw [← presence,← degree_sum H]
  unfold present
  rw [← mean_sum _ (edge _),scale_mean]
  exact sum_congr rfl fun x _ => (t x).symm

end Dense

#print axioms Dense.wedges
#print axioms Dense.count
#print axioms Dense.edge_count
end Bounds86
