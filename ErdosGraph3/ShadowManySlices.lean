import ErdosGraph3.ShadowManyLimit

/-!
# Two disjoint sets of cross-pairs control the link energy

Two slices of the crossing rectangle are disjoint because
one contains x and the other omits x in its first coordinate.
-/

noncomputable section
namespace Bounds1178.Many
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

lemma two_slices {G : SimpleGraph V} {A D X Y : Finset V}
    (p : x ∈ A) (q : z ∈ D) (a : X ⊆ A) (b : Y ⊆ D) (d : x ∉ X) :
    (∑ y ∈ Y, unitAt G.Adj x y) + (∑ y ∈ X, unitAt G.Adj z y) ≤ weight G.Adj A D := by
  let L := cells G.Adj {x} Y
  let R := cells G.Adj X {z}
  have l : (∑ y ∈ Y, unitAt G.Adj x y) = Energy.mass L := by
    change _ = weight G.Adj {x} Y
    rw [weight_sum,sum_singleton]; rfl
  have r : (∑ y ∈ X, unitAt G.Adj z y) = Energy.mass R := by
    change _ = weight G.Adj X {z}
    rw [weight_sum]
    exact sum_congr rfl fun y _ => by
      simp only [degreeIn,sum_singleton,unitAt,G.adj_comm z y]
  have n : Disjoint L R := by
    refine disjoint_left.mpr ?_
    rintro ⟨u,v⟩ c e
    have j : u = x := mem_singleton.mp (mem_cells.mp c).1
    exact d (j ▸ (mem_cells.mp e).1)
  have t : L ∪ R ⊆ cells G.Adj A D := by
    rintro ⟨u,v⟩ m
    rcases mem_union.mp m with m|m
    · obtain ⟨x1,y1,g⟩ := mem_cells.mp m
      exact mem_cells.mpr ⟨(mem_singleton.mp x1).symm ▸ p,b y1,g⟩
    · obtain ⟨x1,y1,g⟩ := mem_cells.mp m
      exact mem_cells.mpr ⟨a x1,(mem_singleton.mp y1).symm ▸ q,g⟩
  rw [l,r]
  have w := card_le_card t
  rw [card_union_of_disjoint n] at w
  unfold Energy.mass weight
  exact_mod_cast w

theorem controls (a : Sparse H h (κ+3)) (k : Linear H h) :
    Energy.System (graph H) (block H) h κ where
  degree := block_size a.shape k
  swap := swap H
  rotate := rotate H
  cross := by
    rintro i x z ⟨dx,e,b,ei,p⟩ ⟨dz,f,c,fi,q⟩ d m
    have t : e ≠ f := by
      rintro rfl
      exact m (mem_block.mpr ⟨dx,dz,d.symm,e,b,ei,p,q⟩)
    have s : Fork H i e f := ⟨b,c,ei,fi,t⟩
    have left : block H i x ⊆ e.erase i := by
      intro y w
      have g := (mem_block.mp w).2.1
      rw [block_eq a.shape k b ei p dx] at w
      exact mem_erase.mpr ⟨g.symm,(mem_sdiff.mp w).1⟩
    have right : block H i z ⊆ f.erase i := by
      intro y w
      have g := (mem_block.mp w).2.1
      rw [block_eq a.shape k c fi q dz] at w
      exact mem_erase.mpr ⟨g.symm,(mem_sdiff.mp w).1⟩
    exact (two_slices (mem_erase.mpr ⟨dx.symm,p⟩) (mem_erase.mpr ⟨dz.symm,q⟩)
      left right (fun w => (mem_block.mp w).2.2.1 rfl)).trans (weight_limit a k s)

#print axioms two_slices
#print axioms controls
end Bounds1178.Many
