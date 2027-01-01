import ErdosGraph3.EarlyRamseyLevels

/-!
# A finite Ramsey upper bound from just the top levels

If the last tested size is 2^j, its weighted clique and density
budgets are both assessed against the terminal selection theorem.
The argument no longer requires a split at every smaller size.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {s i j n q C N t : ℕ} {L R D H : ℝ} {P : Plan s L}

theorem finish_early {c : Finset (Fin N) → Bool} {F : Family (Fin N) L}
    (np : 1 ≤ n) (j₀ : n = 2^(j+s)) (v : n ≤ N)
    (z : Cuts F c P j n (n^s)) (y : Precision P j) (b : Step.Avoid c 3 n false)
    (a : Step.Avoid c 3 n true) (h : 4 * exp (P.radius s) ≤ N)
    (d : limit (n^s) (2^j) n ≤ P.depth 0) (r : limit (n^s) (2^j) n ≤ P.radius 0)
    (e : s*((n^s:ℝ)*P.δ) ≤ 1/4) : False := by
  have t := start h (np.trans v)
  have w : ∀ E ∈ ({⊤} : Finset (SimpleGraph (Fin N))),
      Rare F c (Law.uniform (np.trans v)) (P.radius s) (P.depth s) (j+s) E := by
    intro E _
    apply Rare.empty
    intro x l
    exact a _ (l.1.trans j₀.symm) l.2.2
  obtain ⟨μ,Γ,g,k,o⟩ := levels z y np le_rfl (by simp) t w
  have u : Rich μ Γ (P.radius 0) := by
    intro ν v
    refine le_trans ?_ (k ν v)
    rw [Nat.cast_pow]
    linarith only [e]
  exact stop b u (one_le_pow₀ np) g r d (zero_le_one.trans (P.laws 0 (Nat.zero_le _)))
    (P.cost 0 (Nat.zero_le _)) o

def Prefix (C s j : ℕ) : Prop :=
  let n := 2^(j+s)
  ∀ {N : ℕ}, n ≤ N → ∀ c : Finset (Fin N) → Bool,
    Step.Avoid c 3 n false → Step.Avoid c 3 n true →
    ∀ {t : ℕ}, (100*n*n^s)^10 ≤ t →
    ∀ {D H R : ℝ}, 1 ≤ D → 1 ≤ H → 1 ≤ R →
    ∃ F : Family (Fin N) (cap C t D),
      ∀ i < s, ∀ (σ : Law (Fin N)) (Γ : Finset (SimpleGraph (Fin N))), #Γ ≤ n^s →
      ∀ {d r : ℝ}, 1 ≤ d → d ≤ D → 1 ≤ r → r ≤ R →
      ∃ μ : Law (Fin N), Dom (changeCost C t D H R r) μ σ ∧
        ∀ E ∈ Γ, ∃ (A : SimpleGraph (Fin N)) (G : Fin n → SimpleGraph (Fin N)),
          Cut F c σ μ (changeCost C t D H R r) r (extra C n t d) H d (err t) (j+i) E A G

theorem prefix_of_splitting (z : Splitting C) (u : 1 ≤ j) (w : 3 ≤ 2^(j+s)) :
    Prefix C s j := by
  intro N v c f _ t l D H R d h r
  let n := 2^(j+s)
  obtain ⟨F,k⟩ := z w v c f (one_le_pow₀ (one_le_pow₀ (by decide))) l d h r
  refine ⟨F,?_⟩
  intro i e
  have m : j+i-1+1 = j+i := by omega
  have a : 2^(j+i-1+1) ≤ n := Nat.pow_le_pow_right (by decide) (show j+i-1+1 ≤ j+s by omega)
  have g := k (j+i-1) a
  rw [m] at g
  exact g

#print axioms finish_early
#print axioms prefix_of_splitting
end Bounds562.Early
