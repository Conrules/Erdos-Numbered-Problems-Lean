import ErdosGraph3.RatioPascalLog

/-!
# Bounds on the maximizing directions

For every k ≥ 13 both factors of a maximizing pair are of order k.
Apply the tilted binomial bound and Spencer's diagonal lower bound.
-/

noncomputable section
namespace Bounds627.Pascal
open Finset SimpleGraph Real Filter RamseyGaps Bounds627
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma almost_square (k : ℕ) :
    ∃ s t : ℕ, s*t ≤ k^2 ∧ P k = R (s+1) (t+1) := by
  have z : (pairs k).Nonempty := ⟨(0,0),mem_pairs.mpr (by simp)⟩
  obtain ⟨⟨s,t⟩,v,g⟩ := (pairs k).exists_mem_eq_sup z
    (fun u => R (u.1+1) (u.2+1))
  exact ⟨s,t,(mem_pairs.mp v).2.2,g⟩

lemma short_excluded (i : 13 ≤ k) (h : s*t ≤ k^2) (e : P k = R (s+1) (t+1)) :
    2*(k+1) < 41*t := by
  have l : k+1 ≤ R (s+1) (t+1) := e ▸
    (Spencer.trivial_size (Nat.succ_pos k)).trans (diag_le k)
  have v : 0 < t := by
    by_contra! d
    have g : R (s+1) (t+1) ≤ 1 := (R_choose s t).trans (by simp [show t = 0 by omega])
    omega
  by_contra! q
  have a := short_bound v (h.trans (Nat.pow_le_pow_left (Nat.le_succ k) 2)) q
  have d := a.trans_lt (Spencer.over (show 14 ≤ k+1 by omega))
  have g : (s+t).choose s < RamseyGaps.diag (k+1) := by exact_mod_cast d
  exact g.not_ge ((diag_le k).trans (e.trans_le (R_choose s t)))

lemma wide_limit (i : 0 < k) (h : s*t ≤ k^2) (q : 2*(k+1) < 41*t) :
    s ≤ 21*k := by
  apply Nat.le_of_mul_le_mul_right _ i
  nlinarith only [h,Nat.mul_le_mul_left s q.le,Nat.zero_le (k^2),Nat.zero_le s]

theorem window (i : 13 ≤ k) : ∃ s t : ℕ,
    s*t ≤ k^2 ∧ P k = R (s+1) (t+1) ∧
    2*(k+1) < 41*s ∧ 2*(k+1) < 41*t ∧ s ≤ 21*k ∧ t ≤ 21*k := by
  obtain ⟨s,t,h,e⟩ := almost_square k
  have v := short_excluded i h e
  have g : t*s ≤ k^2 := by rwa [mul_comm]
  have w := short_excluded i g (e.trans (Blocks.swap s t))
  exact ⟨s,t,h,e,w,v,wide_limit (by omega) h v,wide_limit (by omega) g w⟩
#print axioms almost_square
#print axioms short_excluded
#print axioms wide_limit
#print axioms window
end Bounds627.Pascal
