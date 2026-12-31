import ErdosGraph3.ConfigLinkEnough

/-!
# Erdős 1157: no loss in lowering the uniformity

For 2 ≤ u ≤ v and n ≥ ds + v, prove

    ex(n, d+u, ds+v, s) ≤ ex(n, u, v, s).

Keep one distinct face per edge outside a maximal block.
In the block we only require replacement, not containment.
The counting argument ensures there is room even if fewer
than s edges fit on v vertices. There is no error term.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


theorem replace_edges [Fintype V] (w : Uniform H (d+u))
    (a : Avoid H (d*s+v) s) (p : 0 < d) (q : 2 ≤ u) (i : u ≤ v)
    (m : u+s ≤ Fintype.card V)
    (y : ∀ F ⊆ H, Deficit F u → #(ground F) ≤ #F) :
    ∃ K : Finset (Finset V), Uniform K u ∧ Avoid K v s ∧ #K = #H := by
  obtain ⟨B,b⟩ := block_exists a
  obtain ⟨T,t⟩ := b.no_deficit a w p i y
  let J := (H \ B).image T
  have z : #J + #B = #H :=
    congrArg (· + #B) (card_image_of_injOn t.inj) |>.trans (card_sdiff_add_card_eq_card b.sub)
  have l : J ⊆ (univ : Finset V).powersetCard u :=
    fun _ h => mem_powersetCard.mpr ⟨subset_univ _,t.uniform h⟩
  obtain ⟨K,c,j,f⟩ := exists_subsuperset_card_eq l (by omega : #J ≤ #H)
    (by rw [card_powersetCard,card_univ]; exact enough b w p q m t)
  refine ⟨K,fun _ h => (mem_powersetCard.mp (j h)).2,?_,f⟩
  exact pad (project_with_block b a w t) b.small.le c (f.trans z.symm).le

theorem lossless (q : 2 ≤ u) (i : u ≤ v) (m : d*s+v ≤ n) :
    ex n (d+u) (d*s+v) s ≤ ex n u v s := by
  by_cases p : 0 < d
  · have k := Nat.le_mul_of_pos_left s p
    apply ex_le m
    intro A w a
    obtain ⟨K,y,b,j⟩ := replace_edges w a p q i (by rw [Fintype.card_fin]; omega)
      (fun _ h z => z.dense (w.sub h) q)
    exact j.ge.trans (le_ex y b)
  · simp [Nat.eq_zero_of_not_pos p]

#print axioms replace_edges
#print axioms lossless
end Bounds1157.Links
