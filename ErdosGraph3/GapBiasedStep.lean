import ErdosGraph3.GapBiasedCost

/-!
# A lower bound on surviving mass

Of the w+1 units of extension mass per colouring,
at least w+1/2 survive after the two charges.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

lemma step (f : System F b d) (g : System H c r) (w₀ : 0 ≤ w)
    (u : 4*(d:ℝ) ≤ (w+1/2)^b) (v : 4*(r:ℝ)*w^(c+1) ≤ (w+1/2)^c)
    (e : x ∈ S) (p : Growth F H w (w+1/2) (S.erase x)) :
    (w+1/2)*value F H w (S.erase x) ≤ value F H w S := by
  have z : 0 < w+1/2 := by positivity
  have l := charge f e zero_le_one w₀ z p (by simpa using u)
  simp only [one_pow,one_mul] at l
  have t := charge g e w₀ w₀ z p v
  linarith only [l,t,weighted F H w₀ e]

theorem growth (f : System F b d) (g : System H c r) (w₀ : 0 ≤ w)
    (u : 4*(d:ℝ) ≤ (w+1/2)^b) (v : 4*(r:ℝ)*w^(c+1) ≤ (w+1/2)^c)
    (S : Finset V) : Growth F H w (w+1/2) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro T h
    rcases eq_or_ne S T with e|e
    · simp [e]
    obtain ⟨x,i,j⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h,e.symm⟩)
    have p := ih (S.erase x) (erase_ssubset i)
    have a := subset_erase.mpr ⟨h,j⟩
    rw [show #S - #T = #(S.erase x) - #T + 1 by
      have := card_erase_add_one i
      have := card_le_card a
      omega,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (p a) (by positivity)).trans (step f g w₀ u v i p)
#print axioms step
#print axioms growth
end RamseyGaps.Biased
