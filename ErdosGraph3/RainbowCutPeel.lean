import ErdosGraph3.RainbowCutCertificate

/-!
# Greedily removing columns

Each nonterminal step removes at least r times the
row count in columns. Hence k steps suffice whenever
the column count is at most k r times the row count.
The certificate changes the absolute error by at most
a factor of 2^k.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A S D : Finset X} {B T C : Finset Y} {i : Fin n}
  {θ r μ ρ ε δ : ℝ}

theorem peel (U : Uniform R θ ρ n ε) (pt : 0 ≤ θ) (pr : 0 ≤ r) (pe : 0 ≤ ε)
    (L : Latin R c) (big : 2 ≤ θ*r*#A)
    (k : ℕ) (length : (#B:ℝ) ≤ k*r*#A) :
    Certificate R θ r ρ n (2^k * ε) A B := by
  induction k generalizing B with
  | zero =>
    have h : excess R θ A B ≤ 0 := by
      have e : (#B:ℝ) ≤ 0 := by simpa using length
      exact (excess_le R pt A B).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) e)
    exact U.stop pt pr (h.trans (by positivity)) (by simp)
  | succ k ih =>
    by_cases t : excess R θ A B ≤ 2*r*(#A:ℝ)*n
    · exact U.stop pt pr t (le_mul_of_one_le_left pe (one_le_pow₀ (by norm_num)))
    obtain ⟨S,T,s,t,v,e⟩ := negative pt L big (lt_of_not_ge t)
    have m : (#(B \ T):ℝ) + #T = #B := by exact_mod_cast card_sdiff_add_card_eq_card t
    have a : (#(B \ T):ℝ) ≤ k*r*#A := by
      push_cast at length
      linarith only [m,length,v]
    rw [pow_succ',mul_assoc]
    exact (ih a).extend pt pr s t e

lemma Certificate.contract (h : Certificate R θ r ρ n ε A B) (b : #B ≤ n) :
    (1 + θ*r/2)*excess R θ A B ≤ (ρ + θ*r/2*(2*r))*n*#A + ε := by
  obtain ⟨w,a,g⟩ := h
  linarith only [a A B Subset.rfl b,g]

#print axioms peel
#print axioms Certificate.contract
end Bounds810.Cuts
