import ErdosGraph3.ThetaPathCubic

/-!
# Attaching leaves to a theta graph

Any j additional vertices may bring j additional edges. The
transfer adds only a term linear in n. Monotonicity then gives
all smaller edge counts under the same bound.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds766.Growth
open scoped ENat
variable {t n j k l : ℕ}

def loss (t j : ℕ) := 5*t + j*(1+4*t+j)

lemma loss_next (t j : ℕ) :
    loss t (j+1) = loss t j + 2*((2+2*t+j)-1) := by
  rw [show 2+2*t+j-1 = 1+2*t+j by omega]
  unfold loss
  ring

theorem with_leaves (ht : 0 < t) (hn : 125*t^2 ≤ 8*(t-1)*n) (j : ℕ) :
    ∃ H : SimpleGraph (Fin (2+2*t+j)), H.edgeSet.ncard = 3*t+j ∧
      (2*extremalNumber n H - loss t j*n)^3 ≤ (t-1)*t*n^4 := by
  induction j with
  | zero =>
    obtain ⟨H,e,⟨f⟩⟩ := numbered t
    refine ⟨H,e,?_⟩
    simpa [loss] using cubic_bound ht hn (by rw [e]; omega) f.isContained
  | succ j ih =>
    obtain ⟨H,e,h⟩ := ih
    have a : H ≠ ⊥ := by
      rintro rfl
      simp at e
      omega
    obtain ⟨u,v,w⟩ := ne_bot_iff_exists_adj.mp a
    refine ⟨Leaf.attach H u,(Leaf.attached_size H u).trans
      ((congrArg (· + 1) e).trans (Nat.add_assoc _ _ 1)),?_⟩
    apply le_trans _ h
    apply Nat.pow_le_pow_left
    rw [loss_next,add_mul,mul_assoc 2]
    have g := Leaf.leaf_bound w n
    omega

theorem erdos_766_theta (ht : 0 < t) (hn : 125*t^2 ≤ 8*(t-1)*n)
    (size : 2+2*t+j = k) (fit : l ≤ 3*t+j) :
    forcingNumber n k l - 1 ≤ fixed n k l ∧
    (2*fixed n k l - loss t j*n)^3 ≤ (t-1)*t*n^4 := by
  subst k
  obtain ⟨H,e,h⟩ := with_leaves ht hn j
  have s := fit.trans_eq e.symm
  obtain ⟨K,_,v⟩ := minimum n (s.trans (cap H))
  have b : extremalNumber n K ≤ extremalNumber n H := by
    exact_mod_cast v.le.trans (fixed_bound n s)
  have d : forcingNumber n (2+2*t+j) l - 1 ≤ extremalNumber n K := by
    exact_mod_cast (variable_le_fixed n _ _).trans v.ge
  rw [fixed,← v,ENat.toNat_natCast]
  exact ⟨d,(Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ b) _) _).trans h⟩

theorem theta_power (ht : 0 < t) (hn : 125*t^2 ≤ 8*(t-1)*n)
    (size : 2+2*t+j = k) (fit : l ≤ 3*t+j) (pos : 1 ≤ n) :
    (fixed n k l)^3 ≤ max ((loss t j)^3) ((t-1)*t)*n^4 := by
  rcases le_total (fixed n k l) (loss t j*n) with a|a
  · apply (Nat.pow_le_pow_left a 3).trans
    rw [mul_pow]
    exact Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_right pos (by decide))
  have h := (erdos_766_theta ht hn size fit).2
  exact (Nat.pow_le_pow_left (show fixed n k l ≤ 2*fixed n k l-loss t j*n by omega) _).trans
    (h.trans (Nat.mul_le_mul_right _ (le_max_right ..)))

#print axioms with_leaves
#print axioms erdos_766_theta
#print axioms theta_power
end Bounds766.Theta
