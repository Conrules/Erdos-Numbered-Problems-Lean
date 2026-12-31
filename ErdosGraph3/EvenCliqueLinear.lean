import ErdosGraph3.EvenCliqueTangent

/-!
# A linear term for infinitely many orders

Retain the contribution from every clique and from the
vertical direction. The inequality compares to a specified
lower term. It does not assume that term is optimal.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

open Real Filter

theorem correction (h : IsPrimePow q) :
    main (size q) + 226/125*(size q:ℝ) - 46/25*(q:ℝ)^4 ≤ (ex (size q) 5:ℝ) := by
  have p := h.pos
  have e : 4*(q:ℝ)^6+10*(q:ℝ)^5 ≤ (ex (size q) 5:ℝ) := by exact_mod_cast formula h
  have s : (size q:ℝ) = 5*(q:ℝ)^5 + (q:ℝ)^4 := by unfold size;push_cast;rfl
  linarith only [approximate p,e,s]

theorem infinitely_many {c : ℝ} (w : c < 226/125) :
    ∃ᶠ n : ℕ in atTop,
      4*((n:ℝ)/5)^((6:ℝ)/5) + c*(n:ℝ) ≤ (ex n 5:ℝ) := by
  apply frequently_atTop.mpr
  intro n
  obtain ⟨N,v⟩ := exists_nat_gt ((46/25:ℝ)/(226/125-c))
  obtain ⟨q,m,u⟩ := Nat.exists_infinite_primes (N+n+1)
  have h : IsPrimePow q := (isPrimePow_nat_iff q).mpr ⟨q,1,u,by decide,pow_one q⟩
  have z : q ≤ q^4 := Nat.le_self_pow (by decide) _
  refine ⟨size q,by unfold size;omega,?_⟩
  have d : (46/25:ℝ) ≤ (226/125-c)*q := by
    have a := (div_lt_iff₀ (sub_pos.mpr w)).mp
      (v.trans_le (by exact_mod_cast (show N ≤ q by omega) : (N:ℝ) ≤ q))
    linarith only [a]
  have j : (q:ℝ)^5 ≤ (size q:ℝ) := by
    exact_mod_cast (show q^5 ≤ size q by unfold size;omega)
  change main (size q) + c*(size q:ℝ) ≤ _
  linarith only [correction h,mul_le_mul_of_nonneg_right d
    (show 0 ≤ (q:ℝ)^4 by positivity),mul_le_mul_of_nonneg_left j (sub_nonneg.mpr w.le)]

#print axioms correction
#print axioms infinitely_many
end Bounds572.Clique
