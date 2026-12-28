import ErdosGraph3.CubeShapeRepeat

/-!
# Transferring edge and square tests through a parity projection

The m-direction rule runs on the parities of the m classes.
The identities for active directions are exact even on two
distinct copies of the same direction, where a square upstairs
corresponds to an edge downstairs.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

def mass (g : Rules (Fin n)) := ∑ i, present g i
def area (g : Rules (Fin n)) := pairs (whole g) univ

theorem unit_rule (g : Rules (Fin n)) (i : Fin n) : present g i ≤ 1 :=
  ((uniform (Fin n)).mono fun x => ind_le (g i x = 1)).trans_eq ((uniform _).const 1)

theorem unit_pair (g : Rules (Fin n)) (i j : Fin n) : whole g i j ≤ 1 :=
  ((uniform (Fin n)).mono fun x => ind_le (both g i j x)).trans_eq ((uniform _).const 1)

theorem area_nn (g : Rules (Fin n)) : 0 ≤ area g :=
  by
    unfold area pairs whole prob
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (uniform _).nnE fun _ => ind_nn _

theorem area_le (g : Rules (Fin n)) : area g ≤ (n:ℝ)^2 := by
  have u : area g ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) :=
    by
      unfold area pairs
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => unit_pair g i j
  simpa [sq] using u

namespace Plan

variable (D : Plan m n d)

def embed (f : Rules (Fin m)) (g : Rules (Fin n)) : Rules (Fin n) :=
  fun i x => if i ∈ D.used then f (D.lab i) (project D.lab x) else g i x

theorem embed_blind (h : Blind univ f) (b : Blind univ g) : Blind univ (D.embed f g) := by
  intro i hi x
  by_cases z : i ∈ x
  · rw [insert_eq_of_mem z]
  by_cases u : i ∈ D.used
  · rw [embed,embed,if_pos u,if_pos u,project_insert _ z,h.toggle (mem_univ _)]
  rw [embed,embed,if_neg u,if_neg u,b i hi]

theorem embed_edge (f : Rules (Fin m)) (g : Rules (Fin n)) (hi : i ∈ D.used) :
    present (D.embed f g) i = present f (D.lab i) := by
  unfold present
  rw [← uniform_project D.onto (edge f (D.lab i))]
  exact (uniform _).congr fun x => by rw [edge,embed,if_pos hi,edge]

theorem embed_other (f : Rules (Fin m)) (g : Rules (Fin n)) (hi : i ∈ D.spare) :
    present (D.embed f g) i = present g i := by
  have v := (mem_sdiff.mp hi).2
  unfold present
  exact (uniform _).congr fun x => by rw [edge,embed,if_neg v,edge]

theorem embed_pair (f : Rules (Fin m)) (g : Rules (Fin n)) (hi : i ∈ D.used) (hj : j ∈ D.used) :
    whole (D.embed f g) i j = whole f (D.lab i) (D.lab j) := by
  unfold whole prob
  rw [← uniform_project D.onto (fun x => ind (both f (D.lab i) (D.lab j) x))]
  exact (uniform _).congr fun x => by
    simp only [both,twin_iff,embed,if_pos hi,if_pos hj,project_toggle]

theorem mass_embed (f : Rules (Fin m)) (g : Rules (Fin n)) :
    mass (D.embed f g) = d * mass f + ∑ i ∈ D.spare, present g i := by
  rw [mass,D.split_sum,mass,← D.totals (present f)]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ hi => D.embed_edge _ _ hi)
    (sum_congr rfl fun _ hi => D.embed_other _ _ hi)

theorem area_used (f : Rules (Fin m)) (g : Rules (Fin n)) :
    pairs (whole (D.embed f g)) D.used = (d:ℝ)^2 * area f := by
  rw [area,← D.totals₂ (whole f)]
  exact sum_congr rfl fun _ hi => sum_congr rfl fun _ hj => D.embed_pair _ _ hi hj

end Plan

end Shape

#print axioms Shape.area_le
#print axioms Shape.Plan.embed_blind
#print axioms Shape.Plan.mass_embed
#print axioms Shape.Plan.area_used
end Bounds86
