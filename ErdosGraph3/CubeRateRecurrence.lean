import ErdosGraph3.CubeRatePair

/-!
# Rounding a mixture by recursing on only one half

Take a rule of weight at least one half and use it on an
entire facet. Only the opposite facet needs rounding. Its
error is therefore halved. The extra direction is kept full.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rate

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

variable {z : ℝ}

variable {r : Rules (Fin m)} {a b : ℝ}

def Attain (n : ℕ) (p : ℝ) := ∃ f : Rules (Fin n), Blind univ f ∧
  p*n ≤ mass f ∧ area f ≤ profile p*n^2 + 6*n

theorem top (n : ℕ) : Attain n 1 := by
  refine ⟨allOn n,on_blind n,by simp [mass,on_edge],?_⟩
  rw [high (by norm_num) le_rfl,curve]
  linarith only [area_le (allOn n),Nat.cast_nonneg (α := ℝ) n]

theorem first (hp : p ≤ 1) : Attain 1 p := by
  refine ⟨allOn 1,on_blind 1,by simpa [mass,on_edge] using hp,?_⟩
  have w := area_le (allOn 1)
  norm_num at w ⊢
  linarith only [profile_nn hp,w]

theorem next (hm : 0 < m) (hp : p < 1) (ih : ∀ q : ℝ, q ≤ 1 → Attain m q) :
    Attain (m+1) p := by
  obtain ⟨g,q,c,h,v,t⟩ := Rate.half hm hp
  obtain ⟨r,b,u,w⟩ := ih q h
  let D := plan hm (show 0 < 1 by decide) (by omega : m*1 ≤ m+1)
  have e : D.spare.card = 1 := by rw [D.spare_size]; omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.spare.card by omega)
  refine ⟨D.glue j g r,Plan.glue_blind hj c b,?_,?_⟩
  · rw [Plan.glue_mass (by decide) hj,e,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    linarith only [hp,u,density_eq hm g,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) m)]
  have a := Plan.glue_area (by decide) hj g r
  push_cast at a ⊢
  have z := mul_nonneg (profile_nn hp.le) (show (0:ℝ) ≤ 2*m+1 by positivity)
  linarith only [z,a,w,t]

theorem attain (hn : 0 < n) (hp : p ≤ 1) : Attain n p := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    rcases n with _|n
    · omega
    rcases eq_zero_or_pos n with rfl|hm
    · exact first hp
    rcases hp.eq_or_lt with rfl|u
    · exact top _
    exact Rate.next hm u (fun _ w => ih n (Nat.lt_succ_self n) hm w)

end Rate

#print axioms Rate.top
#print axioms Rate.first
#print axioms Rate.next
#print axioms Rate.attain
end Bounds86
