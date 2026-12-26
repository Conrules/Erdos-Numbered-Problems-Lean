import ErdosGraph3.RadoOccupation
import ErdosGraph3.RadoParameter
import ErdosGraph3.RadoDigraph

/-!
# The local occupancy estimate for Erdős problem 112

At any independent-set activity 0 < t <= 1 and tangent point y >= 1,

 (1 + log y) (k(n,3) - n)
   <= (n-1) ( y/t + s (1+2t) (n-1) ).

Here s >= 3 and s >= 2 + log s, and log is natural. No asymptotic
convention or implicit constant is needed. The argument uses the
bipartite structure of the available neighbourhood after conditioning.
-/

noncomputable section
namespace Bounds112
open Finset HardCore Real
variable {V : Type} {G : V → V → Prop} {S : Finset V} {k : ℕ} {s t y : ℝ}

theorem Limited.occupancy (h : Limited G k S) (ht : 0 < t) (small : t ≤ 1)
    (hs : 3 ≤ s) (ls : 2 + log s ≤ s) (hy : 1 ≤ y) :
    (1+log y) * ((#S : ℝ)-k) ≤ k * (y/t + s*(1+2*t)*k) := by
  have hp : 0 < y := by linarith
  have sp : 0 < s := by linarith
  have hly := log_nonneg hy
  have a : 0 ≤ 1+log y+y/t := by positivity
  have b : 0 ≤ s*(1+2*t)/2 := by positivity
  have m := local_to_global (c := 1+log y) h ht a b
    (fun x _ R r => local_test h.free (x := x) (fun _ hy' => (in_rim.mp (r hy')).2)
      ht small hs ls hp)
  linarith only [m]

theorem critical (k : ℕ) :
    ∃ (N : ℕ) (G : Fin N → Fin N → Prop), Limited G k univ ∧ dirRamsey3 (k+1) = N+1 := by
  have p : 0 < dirRamsey3 (k+1) := by
    have h := threshold (k+1) (fun _ _ => False)
    rcases h with ⟨s,b,_⟩|⟨_,_,_,_,_,_,e,_⟩
    · have m := s.card_le_univ
      rw [Fintype.card_fin] at m
      exact (Nat.succ_pos k).trans_le (b.trans m)
    · contradiction
  let N := dirRamsey3 (k+1)-1
  have e : dirRamsey3 (k+1) = N+1 := by unfold N; omega
  have no : ¬ Forces (k+1) N := fun f => by
    have := least_threshold f
    omega
  unfold Forces at no
  push Not at no
  obtain ⟨G,h,t⟩ := no
  refine ⟨N,G,⟨t,?_⟩,e⟩
  intro I _ ind
  by_contra! lt
  exact h I lt ind

theorem erdos112_activity {n : ℕ} (hn : 1 ≤ n) (ht : 0 < t) (small : t ≤ 1)
    (hs : 3 ≤ s) (ls : 2 + log s ≤ s) (hy : 1 ≤ y) :
    (1+log y) * ((directed n 3 : ℝ)-n) ≤
      ((n : ℝ)-1)*(y/t + s*(1+2*t)*((n : ℝ)-1)) := by
  obtain _|k := n
  · omega
  obtain ⟨N,G,h,e⟩ := critical k
  have m := h.occupancy ht small hs ls hy
  rw [card_univ,Fintype.card_fin] at m
  rw [directed_three,e,Nat.cast_succ,Nat.cast_succ]
  linarith only [m]

#print axioms Limited.occupancy
#print axioms erdos112_activity
end Bounds112
