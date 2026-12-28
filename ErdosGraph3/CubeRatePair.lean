import ErdosGraph3.CubeRateSeparate

/-!
# A finite two-point approximation of the minimum

Whenever z > m(m−1) times the limiting profile at p < 1,
two m-direction rules suffice to meet the density threshold
in expectation with off-diagonal cost less than z. Order the
components so that the first has weight at least one half.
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

def Mixture (m : ℕ) (p z : ℝ) :=
  ∃ (g r : Rules (Fin m)) (a b : ℝ), Blind univ g ∧ Blind univ r ∧
    1/2 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ p ≤ a*density g + b*density r ∧ a*off g + b*off r < z

theorem pair (hm : 0 < m) (hp : p < 1) (w : m*((m:ℝ)-1)*profile p < z) :
    Mixture m p z := by
  have u : ¬ Floor m p z := by
    intro h
    obtain ⟨s,t,v⟩ := separate hm hp h
    exact w.not_ge (transfer hm hp.le t v)
  unfold Floor at u
  push Not at u
  obtain ⟨g,r,d,e,a,b,l,y,t,k,v⟩ := u
  rcases le_total b a with q|q
  · exact ⟨g,r,a,b,d,e,by linarith,y,t,k,v⟩
  exact ⟨r,g,b,a,e,d,by linarith,l,by linarith,by linarith only [k],by linarith only [v]⟩

theorem model_value (hm : 0 < m) (u : Blind univ g) :
    profile (density g)*m^2 ≤ area g :=
  test hm u (density_eq hm g).le

theorem chord (hm : 0 < m) (u : Blind univ g) (v : Blind univ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1) :
    profile (a*density g + b*density r) * m^2 ≤ a*area g + b*area r := by
  have h := Shape.convex.2 (Set.mem_Iic.mpr (density_le g))
    (Set.mem_Iic.mpr (density_le r)) ha hb e
  simp only [smul_eq_mul] at h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left (model_value hm u) ha,
    mul_le_mul_of_nonneg_left (model_value hm v) hb]

theorem split (hm : 0 < m) (u : Mixture m p z) :
    ∃ (g : Rules (Fin m)) (q : ℝ), Blind univ g ∧ q ≤ 1 ∧
      p ≤ (density g + q)/2 ∧ (area g + profile q * m^2)/2 ≤ z + m := by
  obtain ⟨g,r,a,b,c,d,ha,hb,t,v,w⟩ := u
  have h : 0 ≤ 2*a-1 := by linarith
  have j : 0 ≤ 2*b := by positivity
  have l : 2*a-1+2*b = 1 := by linarith
  have e := chord hm c d h j l
  refine ⟨g,(2*a-1)*density g + 2*b*density r,c,blend (density_le g) (density_le r) h j l,
    by linarith only [v],?_⟩
  unfold off at w
  linarith only [w,e,mul_le_mul_of_nonneg_left (max_mass g) (show 0 ≤ a by linarith),
    mul_le_mul_of_nonneg_left (max_mass r) hb,congrArg (· * (m:ℝ)) t]

theorem half (hm : 0 < m) (hp : p < 1) :
    ∃ (g : Rules (Fin m)) (q : ℝ), Blind univ g ∧ q ≤ 1 ∧ p ≤ (density g + q)/2 ∧
      (area g + profile q * m^2)/2 ≤ profile p * m^2 + m + 1 := by
  have u : m*((m:ℝ)-1)*profile p < profile p*m^2 + 1 := by
    linarith only [mul_nonneg (profile_nn hp.le) (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨g,q,b,h,v,t⟩ := Rate.split hm (pair hm hp u)
  exact ⟨g,q,b,h,v,by linarith only [t]⟩

end Rate

#print axioms Rate.pair
#print axioms Rate.chord
#print axioms Rate.split
#print axioms Rate.half
end Bounds86
