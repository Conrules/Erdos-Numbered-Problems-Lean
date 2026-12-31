import ErdosGraph3.BicliqueLocalSparse

/-!
# A correction for the two incident stars

An edge in L four-cycles has endpoint degrees summing
to at least 2 + 2√L. Their stars also consume host edges.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

variable [Fintype V]

lemma degrees_mul (h : G.Adj x y) :
    #(corners G x y) ≤ (G.degree y - 1) * (G.degree x - 1) := by
  have j : corners G x y ⊆ (G.neighborFinset y).erase x ×ˢ (G.neighborFinset x).erase y := by
    intro v u
    obtain ⟨a,b,c,d,_⟩ := corner.mp u
    exact mem_product.mpr ⟨mem_erase.mpr ⟨a,(G.mem_neighborFinset _ _).mpr c.symm⟩,
      mem_erase.mpr ⟨b,(G.mem_neighborFinset _ _).mpr d⟩⟩
  have l := card_le_card j
  rwa [card_product,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h.symm),
    card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h),card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at l

theorem degrees_lower (h : G.Adj x y) (p : d^2 ≤ 4 * #(corners G x y)) :
    d+2 ≤ G.degree x + G.degree y := by
  have l := degrees_mul h
  let a := G.degree x-1
  let b := G.degree y-1
  have f : d ≤ a+b := by
    apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by omega : 0 ≤ a+b)
    have e : 4 * (b*a) ≤ (a+b)^2 := by
      exact_mod_cast (show 4*((b:ℝ)*a) ≤ ((a:ℝ)+b)^2 by nlinarith [sq_nonneg ((a:ℝ)-b)])
    exact p.trans ((Nat.mul_le_mul_left _ l).trans e)
  have u := h.degree_pos_left
  have v := h.degree_pos_right
  unfold a b at f
  omega

theorem edge_cost (h : G.Adj x y) (p : d^2 ≤ 4 * #(corners G x y)) :
    #(corners G x y) + 2*(d+1) ≤ 2*G.edgeSet.ncard := by
  have l := budget G x y
  have q := outside_count h
  have u := degrees_lower h p
  have j := card_le_card (show fours G x y ⊆ outside G x y from filter_subset _ _)
  omega
#print axioms degrees_mul
#print axioms degrees_lower
#print axioms edge_cost
end Bounds560.Local
