import ErdosGraph3.PartiteSupport

/-!
# A finite family of exact integer bounds

Use a supporting line for d ↦ binom(d,r) through consecutive
integers k,k+1. The inequalities hold simultaneously for all k.
In particular k may be chosen using a proposed edge count.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


lemma secant (p : 0 < r) (k d : ℕ) :
    k.choose r + d * k.choose (r-1) ≤ d.choose r + k * k.choose (r-1) := by
  rcases le_total k d with h|h
  · induction d, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n q ih =>
      rw [Nat.choose_succ_left _ _ p,Nat.succ_mul]
      have := Nat.choose_le_choose (r-1) q
      omega
  · suffices ∀ n, d ≤ n → n ≤ k →
        n.choose r + d * k.choose (r-1) ≤ d.choose r + n * k.choose (r-1) from this k h le_rfl
    intro n i l
    induction n, i using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      rw [Nat.choose_succ_left _ _ p,Nat.succ_mul]
      have := Nat.choose_le_choose (r-1) (by omega : n ≤ k)
      specialize ih (by omega)
      omega

theorem count [Fintype V] (h : ¬ContainsBox H (t+1) r) :
    ∑ e ∈ level V t, (#(stars H e)).choose r ≤
      (Fintype.card V).choose r * boxNumber (Fintype.card V-r) t r := by
  rw [binomial_moment]
  refine (sum_le_sum (g := fun _ => boxNumber (Fintype.card V-r) t r)
    (fun _ m => smaller h (mem_powersetCard.mp m).2)).trans ?_
  simp

theorem discrete (p : 0 < r) (n t k : ℕ) :
    n.choose t * k.choose r + (t+1) * boxNumber n (t+1) r * k.choose (r-1) ≤
      n.choose r * boxNumber (n-r) t r + n.choose t * (k * k.choose (r-1)) := by
  obtain ⟨A,w,h,c⟩ := achieves n (t+1) p
  have i := sum_le_sum (s := level (Fin n) t) (fun e _ => secant p k #(stars A e))
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,first_moment w,c,sum_const,
    sum_const,level,card_powersetCard,card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at i
  have j := count h
  rw [Fintype.card_fin] at j
  exact i.trans (Nat.add_le_add_right j _)

#print axioms secant
#print axioms count
#print axioms discrete
end Bounds1158
