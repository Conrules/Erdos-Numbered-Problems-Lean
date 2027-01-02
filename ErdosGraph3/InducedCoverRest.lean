import ErdosGraph3.InducedCoverMatch

/-!
# The six vertices outside a square

Four vertices are matched to the square and have residual
degree two. The other two have residual degree three.
-/

noncomputable section
namespace Bounds614.Packing
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

open Six

open Squares (Face Link List4)

structure Rest (G : SimpleGraph V) (B T : Finset V) (u v : V) : Prop where
  left : u ∉ T
  right : v ∉ T
  ne : u ≠ v
  shape : B = ({u,v} : Finset V) ∪ T
  size : #T = 4
  at_left : deg G B u = 3
  at_right : deg G B v = 3
  on_set : ∀ x ∈ T, deg G B x = 2

lemma mates (g : Ten G (A ∪ B)) (d : Disjoint A B) (a : Face G A) :
    ∃ T ⊆ B, #T = 4 ∧ (∃ f, Link G T A f) ∧
      (∀ x ∈ T, deg G B x = 2) ∧ (∀ x ∈ B \ T, deg G B x = 3) := by
  let T := B.filter fun x => deg G A x = 1
  have u : T ⊆ B := filter_subset _ _
  have h (x) (i : x ∈ A) : deg G B x = 1 := by
    have e := g.deg3 _ (mem_union_left _ i)
    rw [apart G d,a.regular x i] at e
    omega
  have j (x) (i : x ∈ A) : deg G T x = 1 := by
    have e : near G B x ⊆ T := by
      intro y m
      obtain ⟨b,p⟩ := mem_near.mp m
      have w := at_most_one g d a b
      have z : 0 < deg G A y := card_pos.mpr ⟨_,mem_near.mpr ⟨i,p.symm⟩⟩
      exact mem_filter.mpr ⟨b,by omega⟩
    have l := contained (x:=x) (G:=G) e fun _ b => (mem_near.mp b).2
    exact (le_antisymm (mono G u x) l).trans (h _ i)
  have t (x) (i : x ∈ T) : deg G A x = 1 := (mem_filter.mp i).2
  have w := transpose G T A
  rw [sum_congr rfl t,sum_congr rfl j,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at w
  refine ⟨T,u,w.trans a.card,match_sets t j w,?_,?_⟩
  · intro x i
    have e := g.deg3 _ (mem_union_right _ (u i))
    rw [apart G d,t x i] at e
    omega
  intro x i
  obtain ⟨b,q⟩ := mem_sdiff.mp i
  have e := g.deg3 _ (mem_union_right _ b)
  rw [apart G d] at e
  have z : deg G A x ≠ 1 := fun r => q (mem_filter.mpr ⟨b,r⟩)
  have := at_most_one g d a b
  omega

theorem rest (g : Ten G (A ∪ B)) (d : Disjoint A B) (a : Face G A) :
    ∃ T u v f, Rest G B T u v ∧ Link G T A f := by
  obtain ⟨T,i,h,⟨f,l⟩,r,t⟩ := mates g d a
  have s := g.size
  rw [card_union_of_disjoint d,a.card] at s
  have b : #(B \ T) = 2 := by rw [card_sdiff_of_subset i,h]; omega
  obtain ⟨u,v,e,q⟩ := card_eq_two.mp b
  have j : u ∈ B \ T := by rw [q];simp
  have w : v ∈ B \ T := by rw [q];simp
  exact ⟨T,u,v,f,⟨(mem_sdiff.mp j).2,(mem_sdiff.mp w).2,e,
    by rw [←q,sdiff_union_of_subset i],h,t u j,t v w,r⟩,l⟩

#print axioms mates
#print axioms rest
end Bounds614.Packing
