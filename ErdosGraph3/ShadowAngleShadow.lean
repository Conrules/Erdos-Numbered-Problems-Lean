import ErdosGraph3.ShadowAngleLinks

/-!
# Ordered shadow triangles and degree second moments

The contribution inside each single link block is
quadratic in its size. All other triangles are bounded
using the global tally, without a worst-case bound
on individual pairs of blocks.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

open Rows

variable {V : Type} [Fintype V] {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

lemma local_bound (a : Shape H h) (l : Linear H h) (i : V) :
    weight (graph H).Adj (nbd (graph H) i) (nbd (graph H) i) ≤
      tally H (inside (angles H) (links H i)) + (side h)^2 * Energy.mass (links H i) := by
  rw [link_weight a l,tally,product_sum _ _ (fun e f => Energy.mass (completions H e f))]
  have t : (side h)^2 * Energy.mass (links H i) =
      ∑ e ∈ links H i, ∑ f ∈ links H i, if e = f then (side h)^2 else 0 := by
    symm
    rw [sum_congr rfl (g := fun _ => (side h)^2) (fun e m => by simp [m])]
    simp [Energy.mass,mul_comm]
  rw [t,← sum_add_distrib]
  refine sum_le_sum ?_
  intro e m
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro f n
  by_cases d : e = f
  · subst f
    have b : (e,e) ∉ angles H := fun z => (mem_angles.mp z).2.2.1 rfl
    rw [if_neg b,if_pos rfl,zero_add]
    apply (weight_le _ _ _).trans
    change Energy.mass (part i e) * Energy.mass (part i e) ≤ _
    rw [part_size a m,sq]
  obtain ⟨c,u⟩ := mem_filter.mp m
  obtain ⟨r,w⟩ := mem_filter.mp n
  rw [if_neg d,add_zero,if_pos (mem_angles.mpr ⟨c,r,d,i,u,w⟩)]
  exact covered a l ⟨c,r,u,w,d⟩

lemma total_bound (a : Shape H h) (l : Linear H h) :
    side h * triangles (graph H) ≤ side h * tally H (angles H) + (side h)^2 * total (graph H) := by
  have y : ∑ i, tally H (inside (angles H) (links H i)) = tally H (angles H) :=
    sum_links a l (fun p => Energy.mass (completions H p.1 p.2))
  rw [triangle_count,← y,total,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  rw [degree_links a l]
  linarith only [mul_le_mul_of_nonneg_left (local_bound a l i) (side_pos h).le]

lemma moment_bound (a : Shape H h) (l : Linear H h) :
    (side h)^2 * Energy.mass (angles H) ≤ moment (graph H) := by
  have y : ∑ i, Energy.mass (inside (angles H) (links H i)) = Energy.mass (angles H) := by
    simpa [Energy.mass] using sum_links a l (fun _ => 1)
  rw [← y,moment,mul_sum]
  refine sum_le_sum ?_
  intro i _
  rw [degree_links a l,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have j := link_pairs H i
  linarith only [j,Energy.mass_nn (links H i)]

#print axioms local_bound
#print axioms total_bound
#print axioms moment_bound
end Bounds1178.Angles
