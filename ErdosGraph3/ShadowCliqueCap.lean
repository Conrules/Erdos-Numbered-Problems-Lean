import ErdosGraph3.ShadowCliqueTriangle

/-!
# Triangle cap from the single cross-pair condition

Between two different link blocks there is at most one
covered pair. We upper bound the within-block terms by
the number of all ordered pairs in a block.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

omit [Fintype V] in
lemma between (a : Free H h) (k : Linear H h) (p : e ∈ links H i)
    (q : f ∈ links H i) (d : e ≠ f) :
    weight (graph H).Adj (part i e) (part i f) ≤ 1 := by
  obtain ⟨u,s⟩ := mem_filter.mp p
  obtain ⟨v,t⟩ := mem_filter.mp q
  have b : Fork H i e f := ⟨u,v,s,t,d⟩
  unfold weight
  norm_cast
  refine card_le_one.mpr ?_
  rintro ⟨x,y⟩ m ⟨z,w⟩ n
  obtain ⟨mx,my,c⟩ := mem_cells.mp m
  obtain ⟨nz,nw,g⟩ := mem_cells.mp n
  obtain ⟨dx,sx⟩ := mem_erase.mp mx
  obtain ⟨dy,sy⟩ := mem_erase.mp my
  obtain ⟨dz,sz⟩ := mem_erase.mp nz
  obtain ⟨dw,sw⟩ := mem_erase.mp nw
  exact Prod.ext (b.rev.unique_end a k sy sw sx sz dy.symm dw.symm dx.symm dz.symm c.symm g.symm)
    (b.unique_end a k sx sz sy sw dx.symm dz.symm dy.symm dw.symm c g)

omit [Fintype V] in
lemma within_link (a : Free H h) (k : Linear H h) (p : e ∈ links H i) :
    ∑ f ∈ links H i, weight (graph H).Adj (part i e) (part i f) ≤
      Energy.mass (links H i) + (side h)^2 := by
  have w (f : Finset V) (t : f ∈ links H i) :
      weight (graph H).Adj (part i e) (part i f) ≤ 1 + if e = f then (side h)^2 else 0 := by
    by_cases d : e = f
    · subst f
      rw [if_pos rfl]
      refine (weight_le _ _ _).trans ?_
      change Energy.mass (part i e) * Energy.mass (part i e) ≤ _
      rw [part_size a.shape p,sq]
      exact le_add_of_nonneg_left zero_le_one
    rw [if_neg d,add_zero]
    exact between a k p t d
  exact (sum_le_sum w).trans (by simp [sum_add_distrib,p,Energy.mass])

lemma at_vertex (a : Free H h) (k : Linear H h) (i : V) :
    side h * weight (graph H).Adj (nbd (graph H) i) (nbd (graph H) i) ≤
    (side h)⁻¹ * (deg (graph H) i)^2 + (side h)^2 * deg (graph H) i := by
  have t := sum_le_sum (s := links H i) fun _ p => within_link a k p
  rw [sum_const,nsmul_eq_mul] at t
  rw [link_weight a.shape k,degree_links a.shape k]
  apply (mul_le_mul_of_nonneg_left t (side_pos h).le).trans
  rw [mul_pow,← mul_assoc ((side h)⁻¹),show (side h)⁻¹ * (side h)^2 = side h by
    rw [sq,← mul_assoc,inv_mul_cancel₀ (side_pos h).ne',one_mul]]
  unfold Energy.mass
  exact le_of_eq (by ring)

theorem cap (a : Free H h) (k : Linear H h) :
    side h * triangles (graph H) ≤
    (side h)⁻¹ * moment (graph H) + (side h)^2 * total (graph H) := by
  rw [triangle_count,mul_sum,moment,mul_sum,total,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => at_vertex a k i

#print axioms between
#print axioms within_link
#print axioms at_vertex
#print axioms cap
end Bounds1178.Cliques
