import ErdosGraph3.InducedCyclesThird

/-!
# Deleting a large group of equivalent edges

Delete a single edge of a large signature class. Every surviving
row avoids the full class, giving a recursive estimate for any excess.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

def slice (F H : Finset (Finset V)) (s : Set (Finset (Finset V))) :=
  H.filter fun e => sig F e = s

lemma total_slice (i : H ⊆ F) (z : V) :
    ∑ s ∈ signatures F, weight z (slice F H s) = weight z H :=
  sum_fiberwise_of_maps_to (fun _ v => mem_image_of_mem (sig F) (i v)) (cost z)

theorem heavy (p : Pairs F) (t : Tight F r) (l : Long z F k) (h : Covers F H)
    (i : H ⊆ F) : ∃ s ∈ signatures F, 2*k ≤ weight z (slice F H s) ∨
      weight z H ≤ 3*r*weight z (slice F H s) := by
  by_cases b : ∀ s ∈ signatures F, ¬ Euler (part F s)
  · obtain ⟨s,u,m⟩ := exists_max_image (signatures F) (fun s => weight z (slice F H s))
      (t.active.image _)
    have a := sum_le_sum m
    rw [total_slice i,sum_const,smul_eq_mul] at a
    exact ⟨s,u,Or.inr (a.trans (Nat.mul_le_mul_right _ (few p t b)))⟩
  push Not at b
  obtain ⟨s,u,m⟩ := b
  have a : Row F (part F s) := ⟨part_sub,m,populated u⟩
  have q : part F s ⊆ slice F H s := fun _ v =>
    mem_filter.mpr ⟨h a v,(mem_filter.mp v).2⟩
  exact ⟨s,u,Or.inl ((a.bound l).trans (weight_le z q))⟩

theorem shrink (p : Pairs F) (d : Dense F (r+1)) (l : Long z F k) (h : Covers F H) :
    ∃ E J, Pairs E ∧ Dense E r ∧ Long z E k ∧ Covers E J ∧
      (weight z J + 2*k ≤ weight z H ∨
       3*(r+1)*weight z J ≤ (3*r+2)*weight z H) := by
  obtain ⟨P,i,t⟩ := select_tight p d
  have q := p.sub i
  let X := H ∩ P
  have u : Covers P X := fun _ a => subset_inter (h (a.up i)) a.sub
  obtain ⟨s,v,b⟩ := heavy q t (l.sub i) u (show X ⊆ P from inter_subset_right)
  obtain ⟨e,j,rfl⟩ := mem_image.mp v
  let Y := X.filter fun f => ¬ sig P f = sig P e
  have c : Dense P (r+1) := ⟨t.active,t.size.ge⟩
  refine ⟨P.erase e,Y,q.sub (erase_subset _ _),c.drop q j,
    l.sub ((erase_subset _ _).trans i),?_,?_⟩
  · intro R a f y
    refine mem_filter.mpr ⟨u (a.up (erase_subset _ _)) y,fun g => ?_⟩
    exact disjoint_left.mp (miss_part a) (mem_filter.mpr
      ⟨(mem_erase.mp (a.sub y)).2,g⟩) y
  have w : weight z (slice P X (sig P e)) + weight z Y = weight z X :=
    sum_filter_add_sum_filter_not X _ _
  have a := weight_le z (show X ⊆ H from inter_subset_left)
  rcases b with b|b
  · exact Or.inl (by omega)
  right
  apply le_trans _ (Nat.mul_le_mul_left (3*r+2) a)
  nlinarith only [b,w,congrArg (fun x => r*x) w]

#print axioms total_slice
#print axioms heavy
#print axioms shrink
end Bounds614.Cycles
