import ErdosGraph3.LocalMooreLow

/-!
# The capacity of the matching

An independent set in the six matched vertices has size at
most three. Opposite ends of an external edge cannot see
opposite ends of a matching edge because that creates a square.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma matching_size (f : Frame G S 14) (v : B ⊆ high G S)
    (j : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y) : #B ≤ 3 := by
  have t (x) (i : x ∈ high G S) :
      deg G B x ≤ if x ∈ high G S \ B then 1 else 0 := by
    by_cases k : x ∈ B
    · rw [if_neg (fun w => (mem_sdiff.mp w).2 k)]
      have a : near G B x = ∅ := eq_empty_of_forall_notMem fun y w =>
        j x k y (mem_near.mp w).1 (mem_near.mp w).2
      rw [deg,a,card_empty]
    rw [if_pos (mem_sdiff.mpr ⟨i,k⟩)]
    exact (degree_le_of_subset G v x).trans_eq (paired f i)
  have b := sum_le_sum t
  rw [swap,sum_congr rfl (fun x i => paired f (v i)),mark_sum sdiff_subset,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,card_sdiff_of_subset v,six f] at b
  omega

lemma opposite (f : Frame G S 14) (e : G.Adj x y) (a : x ∉ high G S)
    (b : y ∉ high G S) (u : z ∈ near G (high G S) x) (v : w ∈ near G (high G S) y) :
    ¬G.Adj z w := by
  intro i
  obtain ⟨m,j⟩ := mem_near.mp u
  obtain ⟨n,k⟩ := mem_near.mp v
  have d : x ≠ w := fun r => a (r.symm ▸ n)
  have l := thin f.cap d e k.symm j i.symm
  exact b (l.symm ▸ m)

lemma to_full (i : z ∈ near G (high G S) x) : z ∈ near G S x :=
  mem_near.mpr ⟨high_sub G S (mem_near.mp i).1,(mem_near.mp i).2⟩
#print axioms matching_size
#print axioms opposite
#print axioms to_full
end Bounds667.Moore
