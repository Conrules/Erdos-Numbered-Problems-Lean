import ErdosGraph3.CubeShapeSelector

/-!
# The cost of mixing two rules

The same spare bit selects the rule for every active direction.
On active pairs both the density and the full-square probability
are exactly the mean of the two input values.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

namespace Plan

variable {D : Plan m n d} {t : Fin n} {r : Rules (Fin m)}

variable (hd : 0 < d) (ht : t ∈ D.spare) (f r : Rules (Fin m))
include hd ht

theorem glue_edge (hi : i ∈ D.used) : present (D.glue t f r) i =
    (present f (D.lab i) + present r (D.lab i))/2 := by
  unfold present
  rw [← select_mean hd ht (edge f (D.lab i)) (edge r (D.lab i))]
  apply (uniform _).congr
  intro x
  by_cases z : t ∈ x <;> simp only [edge,glue,embed,hi,z,if_true,if_false]

theorem glue_pair (hi : i ∈ D.used) (hj : j ∈ D.used) : whole (D.glue t f r) i j =
    (whole f (D.lab i) (D.lab j) + whole r (D.lab i) (D.lab j))/2 := by
  unfold whole prob
  rw [← select_mean hd ht (fun x => ind (both f (D.lab i) (D.lab j) x))
    (fun x => ind (both r (D.lab i) (D.lab j) x))]
  apply (uniform _).congr
  intro x
  simp only [both,twin_iff,glue,toggle_other (other ht hi),toggle_other (other ht hj),
    embed,if_pos hi,if_pos hj,project_toggle]
  split_ifs <;> rfl

theorem glue_mass : mass (D.glue t f r) = d * ((mass f + mass r)/2) + D.spare.card := by
  have u : ∑ i ∈ D.used, present (D.glue t f r) i =
      ∑ i ∈ D.used, (present f (D.lab i) + present r (D.lab i))/2 :=
    sum_congr rfl fun _ hi => glue_edge hd ht _ _ hi
  have v : ∑ i ∈ D.spare, present (D.glue t f r) i = ∑ _i ∈ D.spare, (1:ℝ) := by
    refine sum_congr rfl fun i hi => ?_
    rw [present,show edge (D.glue t f r) i = fun _ => 1 by
      funext x; simp [edge,glue_other ht _ _ hi,ind],(uniform _).const]
  rw [mass,D.split_sum,u,v,D.totals (fun j => (present f j + present r j)/2)]
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,mass,sum_const,nsmul_eq_mul,mul_one]

theorem glue_area : area (D.glue t f r) ≤
    (d:ℝ)^2 * ((area f + area r)/2) + (n:ℝ)^2 - ((m:ℝ)*d)^2 := by
  have z := deficit (D.glue t f r) D.used
  have u : pairs (whole (D.glue t f r)) D.used =
      pairs (fun i j => (whole f (D.lab i) (D.lab j) + whole r (D.lab i) (D.lab j))/2) D.used := by
    unfold pairs
    exact sum_congr rfl fun _ hi => sum_congr rfl fun _ hj => glue_pair hd ht _ _ hi hj
  rw [u,D.size,Nat.cast_mul,
    D.totals₂ (fun i j => (whole f i j + whole r i j)/2)] at z
  simpa only [area,pairs,div_eq_mul_inv,← sum_mul,sum_add_distrib] using z

end Plan

end Shape

#print axioms Shape.Plan.glue_edge
#print axioms Shape.Plan.glue_pair
#print axioms Shape.Plan.glue_mass
#print axioms Shape.Plan.glue_area
end Bounds86
