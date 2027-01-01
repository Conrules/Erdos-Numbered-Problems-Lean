import ErdosGraph3.SplitTrialLive

/-!
# The two ends of a refinement

The uniform law and complete pair graph give a live top level
in a red-free colouring. In a blue-free colouring the terminal
selection theorem excludes every live bottom level, without
using any split.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early

variable {X : Type} [Fintype X] {σ μ : Law X}
  {Γ : Finset (SimpleGraph X)} {f : Finset X → Bool}
  {i s j n C N t q : ℕ} {M r h a b : ℝ}
  {P : Plan s M} {F : Family X M}

variable {f₀ : Finset (Fin N) → Bool} {F₀ : Family (Fin N) M}

lemma uniform_thin (h : 4*exp r ≤ N) (v : 0 < N) :
    Thin (Law.uniform v) r := by
  intro x
  change (N:ℝ)⁻¹ ≤ _
  rw [exp_neg,le_div_iff₀ (by norm_num),mul_comm,←div_eq_mul_inv,
    div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
  exact h

def AtLevel (F : Family X M) (f : Finset X → Bool) (P : Plan s M) (j n i : ℕ) :=
  ∃ σ Γ, Live F f P j n (n^s) i σ Γ

theorem top (np : 1 ≤ n) (j₀ : n = 2^(j+s)) (v : n ≤ N)
    (a : Step.Avoid f₀ 3 n true) (h : 4 * exp (P.radius s) ≤ N)
    (e : s*((n^s:ℝ)*P.δ) ≤ 1/4) : AtLevel F₀ f₀ P j n s := by
  have k := np.trans v
  refine ⟨Law.uniform k,{⊤},by simp,uniform_thin h k,?_,?_⟩
  · intro ν u
    apply le_trans _ (start h k ν u)
    rw [Nat.cast_pow]
    linarith only [e]
  intro E _
  apply Rare.empty
  intro x l
  exact a _ (l.1.trans j₀.symm) l.2.2

theorem bottom (np : 1 ≤ n) (b : Step.Avoid f₀ 3 n false)
    (d : Early.limit (n^s) (2^j) n ≤ P.depth 0)
    (r : Early.limit (n^s) (2^j) n ≤ P.radius 0) :
    ¬AtLevel F₀ f₀ P j n 0 := by
  rintro ⟨σ,Γ,z⟩
  have w : Rich σ Γ (P.radius 0) := by
    intro ν u
    simpa using z.cover ν u
  exact Early.stop b w (one_le_pow₀ np) (by simpa using z.count) r d
    (zero_le_one.trans (P.laws 0 (Nat.zero_le _))) (P.cost 0 (Nat.zero_le _)) z.rare

#print axioms uniform_thin
#print axioms top
#print axioms bottom
end Bounds562.Trial
