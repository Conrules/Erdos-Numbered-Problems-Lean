import ErdosGraph3.LocalGirthLog

/-!
# Summing the log recurrence at a fixed vertex

Sum over incoming edges at y. Their contribution at step k+1
is at least the previous outgoing contribution plus the degree
of y times the log of its branching factor.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

lemma walks_ratio (f : Floor G S 2) (i : x ∈ S) (j : y ∈ S)
    (e : G.Adj x y) (k : ℕ) :
    log ((deg G S y:ℝ)-1) + (∑ z ∈ (near G S y).erase x, log (walks G S k y z)) /
      ((deg G S y:ℝ)-1) ≤ log (walks G S (k+1) x y) := by
  have a := fan_size i e
  have t := f y j
  have l : ((deg G S y:ℝ)-1) = #((near G S y).erase x) := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast a.symm
  rw [l,walks,Nat.cast_sum]
  refine log_sum (card_pos.mp (by omega)) ?_
  intro z h
  obtain ⟨u,b⟩ := mem_near.mp (mem_erase.mp h).2
  exact Nat.cast_pos.mpr (walks_pos f j u b k)

theorem income (f : Floor G S 2) (j : y ∈ S) (k : ℕ) :
    entropy (deg G S y) + (∑ z ∈ near G S y, log (walks G S k y z)) ≤
      ∑ x ∈ near G S y, log (walks G S (k+1) x y) := by
  have a := sum_le_sum (s := near G S y) fun x i =>
    walks_ratio f (mem_near.mp i).1 j (mem_near.mp i).2.symm k
  have b := fan_sum (T := near G S y) (g := fun z => log (walks G S k y z)) (degree_two f j)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at a
  unfold deg at a
  rw [b] at a
  exact a

theorem reverse (G : SimpleGraph V) (S : Finset V) (g : V → V → ℝ) :
    (∑ x ∈ S, ∑ y ∈ near G S x, g x y) = ∑ y ∈ S, ∑ x ∈ near G S y, g x y := by
  simp only [near,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · rw [if_pos h,if_pos h.symm]
  rw [if_neg h,if_neg (mt G.adj_symm h)]
#print axioms walks_ratio
#print axioms income
#print axioms reverse
end Bounds667.Growth
