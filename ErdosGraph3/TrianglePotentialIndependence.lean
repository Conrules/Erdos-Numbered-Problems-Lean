import ErdosGraph3.TrianglePotentialAverage

/-!
# Shearer's degree sequence bound

In a triangle-free graph with independence number at most k,
the sum of the degree weights is at most k. Since the maximum
degree is also at most k, this gives a finite Ramsey bound.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

theorem bound (g : Avoid G S 2 k) : weight G S ≤ k := by
  induction k generalizing S with
  | zero => simp [g.2.empty,weight]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with e|p
    · simp [e,weight]; positivity
    have q : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr p
    have a := average g.1
    have b : (∑ z ∈ S, weight G (near Gᶜ S z)) ≤ ∑ _ ∈ S, (k:ℝ) := by
      refine sum_le_sum fun z i => ih ⟨g.1.restrict (fun _ j => (mem_near.mp j).1),
        g.2.drop (fun _ j => (mem_near.mp j).1) i fun _ j => (mem_near.mp j).2⟩
    rw [sum_const,nsmul_eq_mul] at b
    have t := le_of_mul_le_mul_left (a.trans b) q
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [t]

theorem order (g : Avoid G S 2 k) : #S * f k ≤ (k:ℝ) := by
  have a : (∑ _ ∈ S, f k) ≤ weight G S :=
    sum_le_sum fun _ i => decreasing (degree_le g i)
  rw [sum_const,nsmul_eq_mul] at a
  exact a.trans (bound g)

theorem ramsey (k : ℕ) : ((R 3 (k+1):ℝ)-1) * f k ≤ (k:ℝ) := by
  by_cases p : 0 < R 3 (k+1)
  · obtain ⟨G,g⟩ := witness (m := 2) (n := k) (Nat.sub_lt p Nat.one_pos)
    have a := order g
    simpa only [card_univ,Fintype.card_fin,Nat.cast_sub p,Nat.cast_one] using a
  rw [Nat.eq_zero_of_not_pos p,Nat.cast_zero]
  linarith only [positive k,Nat.cast_nonneg (α := ℝ) k]

#print axioms bound
#print axioms order
#print axioms ramsey
end Bounds544.Shearer
