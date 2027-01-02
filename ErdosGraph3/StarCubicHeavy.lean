import ErdosGraph3.StarCubicPetersen
import ErdosGraph3.StarThree

/-!
# Retain the missing pairs in the second moment

At even degree every vertex with two unpaired neighbours
has exactly two red neighbours in the same class. Both of
these pairs are missing from the two-step count. We keep
this correction and the contribution inside the class.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

variable (h : Near G m 3)

include h

lemma moment (S : Finset V) :
    ∑ y, hit G S y ^ 2 + inside (gap G) S =
      (#S : ℝ)*((#S : ℝ)+m) := by
  have r : ∑ y, hit G S y ^ 2 = ∑ x ∈ S, ∑ z ∈ S, (M G * M G) x z := by
    have p (y : V) : hit G S y ^ 2 =
        ∑ x ∈ S, ∑ z ∈ S, M G x y * M G y z := by
      simp_rw [← mul_sum,← sum_mul]
      rw [sq]
      have a : ∑ x ∈ S, M G x y = hit G S y :=
        sum_congr rfl fun x _ => by simp [M,G.adj_comm x y]
      rw [a]
      rfl
    simp_rw [p]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  rw [r,inside,← sum_add_distrib]
  have u (x : V) (i : x ∈ S) :
      ∑ z ∈ S, (M G * M G) x z + hit (gap G) S x = (#S:ℝ)+m := by
    have w (z : V) : (M G * M G) x z + M (gap G) x z =
        1 + (if x = z then (m:ℝ) else 0) := by
      have b := congrArg (fun B => B x z) h.sq
      simpa [Matrix.one_apply,add_comm] using b
    rw [hit,← sum_add_distrib]
    simp only [w,sum_add_distrib]
    simp [i]
  rw [sum_congr rfl u,sum_const,nsmul_eq_mul]

lemma internal (odd : Odd m) (hx : x ∈ heavy G 2) :
    hit G (heavy G 2) x = 2 ∧ 2 ≤ hit (gap G) (heavy G 2) x := by
  have e := h.three_level odd x
  have ht : #(unpaired G x) = 2 := e.resolve_left (by have := mem_heavy.mp hx; omega)
  have g (y : V) (hy : y ∈ unpaired G x) : y ∈ heavy G 2 := by
    obtain ⟨r,s⟩ := mem_unpaired.mp hy
    have p := card_pos.mpr ⟨x,mem_unpaired.mpr ⟨r.symm,s.symm⟩⟩
    have q := h.three_level odd y
    rw [mem_heavy]
    omega
  have a := h.heavy_neighbors (by decide) hx
  rw [ht,Nat.cast_ofNat] at a
  refine ⟨a.antisymm ?_,?_⟩
  · rw [hit_card]
    have s : unpaired G x ⊆ heavy G 2 ∩ G.neighborFinset x :=
      fun y p => mem_inter.mpr ⟨g y p,(mem_inter.mp p).1⟩
    exact_mod_cast ht ▸ card_le_card s
  · rw [hit_card]
    have s : unpaired G x ⊆ heavy G 2 ∩ (gap G).neighborFinset x :=
      fun y p => mem_inter.mpr ⟨g y p,(mem_inter.mp p).2⟩
    exact_mod_cast ht ▸ card_le_card s

end EvenDegree
#print axioms EvenDegree.moment
#print axioms EvenDegree.internal
end Bounds552.Cubic
