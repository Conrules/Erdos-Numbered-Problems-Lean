import ErdosGraph3.StarCubicMeeting

/-!
# An incidence inequality with a free parameter

Test the neighbourhood counts against a constant u.
On a set where the counts are at most c, the squared
error is at least (u−c)². For the full triples the
neighbourhood comparison supplies c=6.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

variable (h : Near G m 3)

include h

theorem full_bound (hx : x ∈ fulls G) : hit G (actives G) x ≤ 6 := by
  let D := gap G
  let W (z : V) := (D.neighborFinset z).erase x
  have sub : actives G ∩ G.neighborFinset x ⊆ (D.neighborFinset x).biUnion W := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    rw [mem_neighborFinset] at b
    obtain ⟨z,xz,yz⟩ := meeting h (mem_filter.mp hx).2 (mem_filter.mp a).2 b
    exact mem_biUnion.mpr ⟨z,(D.mem_neighborFinset _ _).mpr xz,
      mem_erase.mpr ⟨b.ne.symm,(D.mem_neighborFinset _ _).mpr yz.symm⟩⟩
  have cnt (z : V) (hz : z ∈ D.neighborFinset x) : #(W z) = 3-1 := by
    have e := (D.mem_neighborFinset _ _).mp hz
    unfold W
    rw [card_erase_of_mem ((D.mem_neighborFinset _ _).mpr e.symm),
      card_neighborFinset_eq_degree,h.missing]
  have a := (card_le_card sub).trans card_biUnion_le
  rw [sum_congr rfl cnt,sum_const,smul_eq_mul,card_neighborFinset_eq_degree,h.missing] at a
  rw [hit_card]
  norm_num at a
  exact_mod_cast a


theorem cut (S T : Finset V) (c u : ℝ) (le : c ≤ u) (b : ∀ x ∈ T, hit G S x ≤ c) :
    2*u*(#S:ℝ)*(m+1) + (u-c)^2*#T ≤
      (#S:ℝ)*(#S+(m:ℝ)) + u^2*(Fintype.card V:ℝ) := by
  have w (x : V) :
      2*u*hit G S x + (if x ∈ T then (u-c)^2 else 0) ≤ hit G S x^2+u^2 := by
    split
    next q =>
      have i := b x q
      linarith only [pow_le_pow_left₀ (sub_nonneg.mpr le)
        (sub_le_sub_left i u) 2]
    linarith only [sq_nonneg (hit G S x-u)]
  have t := sum_le_sum (s := univ) (fun x _ => w x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,h.hits,← sum_filter,
    show univ.filter (fun x => x ∈ T) = T by ext; simp,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_univ] at t
  linarith only [t,h.hit_square S]

end EvenDegree
#print axioms EvenDegree.full_bound
#print axioms EvenDegree.cut
end Bounds552.Cubic
