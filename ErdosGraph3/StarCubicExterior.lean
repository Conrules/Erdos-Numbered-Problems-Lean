import ErdosGraph3.StarCubicDetour

/-!
# Exact second trace and a quadratic restriction

The two remaining links in a complete defect component
are joined by the matching. Away from these components
the detour argument bounds the number of red edges
entering them by two, regardless of the spectrum.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

namespace Frame
variable (h : Frame G m)

include h


lemma closed_rest (i : Solid G x) (q : y ∈ rest G x) : h.t y ∈ rest G x := by
  have e := link_iff.mp q
  have a : h.t y ∈ block G x := by
    rw [← i y (block_mem.mpr (.inr e.1))]
    exact block_mem.mpr (.inr (h.defect y))
  have v : h.t y ≠ x := fun f => e.symm.2 (f ▸ h.edge y)
  exact link_iff.mpr ⟨(block_mem.mp a).resolve_left v,
    fun p => (gap_iff.mp e.1).2 _ p (h.edge y)⟩

lemma second_exact : second G = 2*(#(solids G):ℝ) := by
  apply h.second_trace.antisymm
  have p (x : V) : (if Solid G x then (2:ℝ) else 0) ≤ inside G (rest G x) := by
    split
    next g =>
      have t : ∑ _ ∈ rest G x, (1:ℝ) ≤ inside G (rest G x) := by
        apply sum_le_sum
        intro y q
        rw [hit_card,Nat.one_le_cast]
        exact card_pos.mpr ⟨h.t y,mem_inter.mpr ⟨h.closed_rest g q,
          (G.mem_neighborFinset _ _).mpr (h.edge y)⟩⟩
      rw [sum_const,nsmul_eq_mul,h.links,Nat.cast_ofNat,mul_one] at t
      exact t
    exact inside_nonneg G _
  rw [second_eq]
  have u := sum_le_sum (s := univ) (fun x _ => p x)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm] at u
  exact u

lemma exterior (x : V) :
    14*hit G (solids G) x ≤ hit G (solids G) x ^ 2 + 24 +
      (if Solid G x then 25 else 0) := by
  split
  · linarith only [sq_nonneg (hit G (solids G) x-7)]
  next v =>
    have z : hit G (solids G) x ≤ 2 := by
      rw [hit_card]
      exact_mod_cast h.outside v
    linarith only [z,sq_nonneg (hit G (solids G) x-2)]

lemma exterior_sum :
    14*((m:ℝ)+1)*(#(solids G):ℝ) ≤
      (#(solids G):ℝ)*((#(solids G):ℝ)+m) + 24*(Fintype.card V:ℝ) + 25*#(solids G) := by
  have t := sum_le_sum (s := univ) (fun x _ => h.exterior x)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    h.toNear.hits,← sum_filter,sum_const,nsmul_eq_mul] at t
  unfold solids at t ⊢
  linarith only [t,h.toNear.hit_square (univ.filter (Solid G))]

end Frame
#print axioms Frame.second_exact
#print axioms Frame.exterior_sum
end Bounds552.Cubic
