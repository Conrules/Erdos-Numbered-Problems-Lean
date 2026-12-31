import ErdosGraph3.ShadowManySlices
import ErdosGraph3.ShadowCliqueScale

/-!
# The triangle bound for k−3 cross-pairs per link-block pair

We retain a separate parameter for the coefficient of the
degree second moment. Thus an improved aggregate crossing
estimate can be used without repeating the energy proof.
-/

noncomputable section
namespace Bounds1178.Many
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks
open scoped Classical

open Rows Cliques

variable {V : Type} [Fintype V] {H E F : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {W : V → V → ℝ} {b c ε δ : ℝ}

omit [Fintype V] in
lemma across (a : Sparse H h (κ+3)) (k : Linear H h) (p : e ∈ links H i) :
    ∑ f ∈ links H i, weight (graph H).Adj (part i e) (part i f) ≤
      Energy.mass (links H i)*κ + (side h)^2 := by
  have w (f : Finset V) (t : f ∈ links H i) :
      weight (graph H).Adj (part i e) (part i f) ≤
        (κ:ℝ) + if e = f then (side h)^2 else 0 := by
    by_cases d : e = f
    · subst f
      rw [if_pos rfl]
      refine (weight_le _ _ _).trans ?_
      change Energy.mass (part i e) * Energy.mass (part i e) ≤ _
      rw [part_size a.shape p,sq]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [if_neg d,add_zero]
    exact weight_limit a k (show Fork H i e f from
      ⟨(mem_filter.mp p).1,(mem_filter.mp t).1,(mem_filter.mp p).2,(mem_filter.mp t).2,d⟩)
  exact (sum_le_sum w).trans (by simp [sum_add_distrib,p,Energy.mass])

lemma local_triangles (a : Sparse H h (κ+3)) (k : Linear H h) (i : V) :
    side h * weight (graph H).Adj (nbd (graph H) i) (nbd (graph H) i) ≤
    (κ:ℝ) * ((side h)⁻¹ * (deg (graph H) i)^2) + (side h)^2 * deg (graph H) i := by
  have t := sum_le_sum (s := links H i) fun _ p => across a k p
  rw [sum_const,nsmul_eq_mul] at t
  rw [link_weight a.shape k,degree_links a.shape k]
  apply (mul_le_mul_of_nonneg_left t (side_pos h).le).trans
  rw [mul_pow,← mul_assoc ((side h)⁻¹),show (side h)⁻¹ * (side h)^2 = side h by
    rw [sq,← mul_assoc,inv_mul_cancel₀ (side_pos h).ne',one_mul]]
  unfold Energy.mass
  exact le_of_eq (by ring)

def Cap (H : Finset (Finset V)) (h : ℕ) (c : ℝ) :=
  side h * triangles (graph H) ≤ c * moment (graph H) + (side h)^2 * total (graph H)

theorem basic_cap (a : Sparse H h (κ+3)) (k : Linear H h) :
    Cap H h (κ * (side h)⁻¹) := by
  rw [Cap,triangle_count,mul_sum,moment,mul_sum,total,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc (κ:ℝ)]
  exact local_triangles a k i

#print axioms across
#print axioms local_triangles
#print axioms basic_cap
end Bounds1178.Many
