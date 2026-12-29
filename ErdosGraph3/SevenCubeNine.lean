import ErdosGraph3.SevenCubeRoot
import ErdosGraph3.SevenCubeBipartite

/-!
# A fixed forbidden graph at (7,9) in Erdős 766

The upper estimate uses the punctured cube. In particular, the
minimum among all fixed patterns has leading coefficient at most
1/√2. The variable forcing number is one higher at most.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

def cap (n : ℕ) := Real.sqrt 2/2*n*Real.sqrt n +
  (Real.sqrt (Real.sqrt n)+9/2)*n

theorem corner_bound (no : ¬corner ⊑ G) : (G.edgeSet.ncard:ℝ) ≤ cap (Fintype.card V) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h|h
  · have t := corner_quadratic no (show (0:ℝ) ≤ 1 by norm_num)
    rw [h] at t ⊢
    simp [cap] at t ⊢
    by_contra! bad
    have e : (0:ℝ) < G.edgeSet.ncard := by exact_mod_cast (Nat.pos_of_ne_zero bad)
    exact t.not_gt (by positivity)
  obtain ⟨p,u,v⟩ := fourth_root h
  have e := extract (e := G.edgeSet.ncard) p (by
    rw [v]
    exact corner_quadratic no (by positivity))
  rw [v,u] at e
  exact e

theorem extremal_corner (n : ℕ) : (extremalNumber n corner:ℝ) ≤ cap n := by
  obtain ⟨G,f,t⟩ := maximal_free n (H := corner) (by rw [corner_size]; decide)
  have w := corner_bound (G := G) f
  rwa [Fintype.card_fin,t] at w

open scoped ENat

theorem erdos_766_7_9 (n : ℕ) :
    ∃ m : ℕ, (m : ℕ∞) = minExtremalNumber n 7 9 ∧
      (m:ℝ) ≤ cap n ∧ forcingNumber n 7 9 ≤ m+1 := by
  obtain ⟨H,_,t⟩ := minimum n (k := 7) (l := 9) (by decide)
  have q : extremalNumber n H ≤ extremalNumber n corner := by
    exact_mod_cast t.le.trans (by_pattern _ corner_size)
  have w : forcingNumber n 7 9 - 1 ≤ extremalNumber n H := by
    exact_mod_cast (variable_le_fixed n 7 9).trans t.ge
  exact ⟨_,t,(Nat.cast_le.mpr q).trans (extremal_corner n),by omega⟩

theorem nine_upper (n : ℕ) : ((minExtremalNumber n 7 9).toNat:ℝ) ≤
    Real.sqrt 2/2*n*Real.sqrt n + (Real.sqrt (Real.sqrt n)+9/2)*n := by
  obtain ⟨_,e,h,_⟩ := erdos_766_7_9 n
  rwa [← e,ENat.toNat_natCast]

#print axioms corner_bound
#print axioms extremal_corner
#print axioms erdos_766_7_9
#print axioms nine_upper
end Bounds766.Seven
