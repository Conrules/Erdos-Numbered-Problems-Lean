import ErdosGraph3.ConfigLinkDense

/-!
# Separating the part that admits an injective projection

Choose as many as possible of at most s edges using at most
d vertices per edge in total. Every obstruction in the rest
would enlarge this block or complete a forbidden set of s edges
using a suitable prefix.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


structure Block (H B : Finset (Finset V)) (d s : ℕ) : Prop where
  sub : B ⊆ H
  small : #B < s
  bound : #(ground B) ≤ d * #B
  maximal : ∀ ⦃G⦄, G ⊆ H → #G ≤ s → #(ground G) ≤ d * #G → #G ≤ #B

lemma block_exists (a : Avoid H (d*s+v) s) : ∃ B, Block H B d s := by
  let Z := H.powerset.filter (fun G => #G ≤ s ∧ #(ground G) ≤ d * #G)
  have z : ∅ ∈ Z := by simp [Z,ground]
  obtain ⟨B,i,q⟩ := exists_max_image Z card ⟨_,z⟩
  obtain ⟨m,p,b⟩ := mem_filter.mp i
  have j := mem_powerset.mp m
  refine ⟨B,j,?_,b,fun G t u h => q G (mem_filter.mpr ⟨mem_powerset.mpr t,u,h⟩)⟩
  by_contra! c
  have y := p.antisymm c
  have := a j y
  rw [y] at b
  omega

lemma Block.free (b : Block H B d s) (a : Avoid H (d*s+v) s) {G : Finset (Finset V)}
    (p : G ⊆ H \ B) (c : #B + #G = s) : d * #G + v < #(ground G) := by
  have y : #(B ∪ G) = s := by
    rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono_right p),c]
  have t := a (union_subset b.sub (p.trans sdiff_subset)) y
  rw [ground_union,← c,Nat.mul_add] at t
  have z := card_union_le (ground B) (ground G)
  have := b.bound
  omega

lemma Block.no_deficit
    (b : Block H B d s) (a : Avoid H (d*s+v) s) (j : Uniform H (d+u))
    (p : 0 < d) (i : u ≤ v)
    (y : ∀ F ⊆ H, Deficit F u → #(ground F) ≤ #F) :
    ∃ T, Projection (H \ B) u T := by
  rcases alternative (H \ B) u with c|⟨F,h,m⟩
  · exact c
  have w := j.sub (h.trans sdiff_subset)
  have l := b.small
  by_cases e : s ≤ #B + #F
  · obtain ⟨E,g,f,k⟩ := m.reach w (by omega : s - #B ≤ #F)
    have r := b.free a (g.trans h) (by omega)
    rw [f] at r
    omega
  have r : #(ground F) ≤ d * #F :=
    (y _ (h.trans sdiff_subset) m).trans (Nat.le_mul_of_pos_left _ p)
  have y := card_union_of_disjoint (disjoint_sdiff_self_right.mono_right h)
  have t : #(ground (B ∪ F)) ≤ d * #(B ∪ F) := by
    rw [ground_union,y,Nat.mul_add]
    exact (card_union_le ..).trans (Nat.add_le_add b.bound r)
  have z := b.maximal (union_subset b.sub (h.trans sdiff_subset)) (by omega) t
  have := m.bad
  omega

#print axioms block_exists
#print axioms Block.free
#print axioms Block.no_deficit
end Bounds1157.Links
