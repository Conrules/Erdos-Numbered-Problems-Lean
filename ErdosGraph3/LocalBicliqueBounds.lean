import ErdosGraph3.LocalBicliqueCopies

/-!
# A finite comparison for five vertices

The forced clique number H(5,5,n) and the Ramsey number
R(K₂,₃,Kₖ) determine each other up to logarithmic factors.
The lower direction also applies to larger bicliques.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open Bounds87 (avoid_lower hit_upper)

theorem lower (u : r < 2*p) (e : r+q = (p+2).choose 2) (n : ℕ) :
    n < R2 p (H (p+2) q n + 1) := by
  obtain ⟨G,h,g⟩ := extremal e n
  have t : (completeGraph (Fin (H (p+2) q n + 1))).Free Gᶜ := by
    intro i
    rw [limited_iff] at g
    apply not_not.mpr g
    rw [not_cliqueFree_iff_top_isContained]
    exact i
  simpa only [Fintype.card_fin] using avoid_lower G (forbid (cap_of_limit h u)) t

lemma realization (e : n < R2 (d+1) (k+1)) :
    ∃ G : SimpleGraph (Fin n), Cap G (d+1) ∧ Limited Gᶜ univ k := by
  by_contra t
  refine e.not_ge (hit_upper fun C => or_iff_not_imp_left.mpr fun h => ?_)
  have i : ¬ Limited Cᶜ univ k := fun j => t ⟨C,of_free h,j⟩
  rw [limited_iff,not_cliqueFree_iff_top_isContained] at i
  exact i

theorem upper (e : n < R2 3 (k+1)) (a : 1 ≤ b) (l : n < 2^b) :
    H 5 5 n ≤ (48*b+1)*k := by
  obtain ⟨G,h,g⟩ := realization (d := 2) e
  obtain ⟨J,i,j,u⟩ := Choices.thinning_explicit (d := 2) (h.book univ) (by decide) a
    (by simpa using l) g
  have v := (local_iff (by decide : 5+5 = (5:ℕ).choose 2)).mpr (five (h.mono i) j)
  exact H_upper v u

theorem improved (e : n < R2 3 (k+1)) (a : 1 ≤ b) (l : n < 2^b) :
    H 5 5 n * log (((48:ℝ)*b+2)/5) ≤ k * ((48:ℝ)*b-3) := by
  obtain ⟨G,h,g⟩ := realization (d := 2) e
  obtain ⟨J,m,i,j,u,w⟩ := Choices.thinning_log (d := 2) (h.book univ) (by decide) a
    (by simpa using l) g
  have v := (local_iff (by decide : 5+5 = (5:ℕ).choose 2)).mpr (five (h.mono i) j)
  have t : (H 5 5 n:ℝ) ≤ m := by exact_mod_cast H_upper v u
  have r : (1:ℝ) ≤ b := by exact_mod_cast a
  refine (mul_le_mul_of_nonneg_right t (log_nonneg ?_)).trans ?_
  · rw [le_div_iff₀ (by norm_num)]
    linarith only [r]
  norm_num [Choices.bound,Choices.factor] at w
  linarith only [w]
#print axioms lower
#print axioms realization
#print axioms upper
#print axioms improved
end Bounds667.Pair
