import ErdosGraph3.CubeRateTransfer

/-!
# Only two sampled rules are needed

If the cost of every two-point mixture meeting the edge
target is at least z, slopes from points to the left and
right of the target have a common separator. Its slope is
nonnegative since mass above the target is allowed.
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

def Floor (m : ℕ) (p z : ℝ) :=
  ∀ g r : Rules (Fin m), Blind univ g → Blind univ r →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 → p ≤ a*density g + b*density r →
      z ≤ a*off g + b*off r

theorem point (h : Floor m p z) (u : Blind univ g) (t : p ≤ density g) : z ≤ off g := by
  simpa using h g g u u 1 0 zero_le_one le_rfl (by norm_num) (by simpa using t)

theorem bridge (h : Floor m p z) (u : Blind univ g) (v : Blind univ r)
    (w : density g < p) (t : p < density r) :
    (z-off g)/(p-density g) ≤ (off r-z)/(density r-p) := by
  have l := sub_pos.mpr (w.trans t)
  have a := sub_pos.mpr t
  have b := sub_pos.mpr w
  have y := h g r u v ((density r-p)/(density r-density g))
    ((p-density g)/(density r-density g)) (div_nonneg a.le l.le) (div_nonneg b.le l.le)
    (by rw [← add_div]; exact (div_eq_iff l.ne').mpr (by ring))
    (by rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]; apply (le_div_iff₀ l).mpr
        exact le_of_eq (by ring))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div] at y
  apply (div_le_div_iff₀ b a).mpr
  linarith only [(le_div_iff₀ l).mp y]

def slopes (m : ℕ) (p z : ℝ) := {s : ℝ | ∃ g : Rules (Fin m),
    Blind univ g ∧ p < density g ∧ s = (off g-z)/(density g-p)}

theorem on_density (hm : 0 < m) : density (allOn m) = 1 := by
  rw [← mul_left_inj' (by positivity : (m:ℝ) ≠ 0),density_eq hm,one_mul]
  simp [mass,on_edge]

theorem separate (hm : 0 < m) (hp : p < 1) (h : Floor m p z) :
    ∃ s : ℝ, 0 ≤ s ∧ Supports m p z s := by
  have u : (slopes m p z).Nonempty :=
    ⟨_,allOn m,on_blind _,by rwa [on_density hm],rfl⟩
  have nn : ∀ x ∈ slopes m p z, 0 ≤ x := by
    rintro _ ⟨g,b,t,rfl⟩
    exact div_nonneg (sub_nonneg.mpr (point h b t.le)) (sub_nonneg.mpr t.le)
  let s := sInf (slopes m p z)
  refine ⟨s,le_csInf u nn,?_⟩
  intro g b
  rcases lt_trichotomy (density g) p with w|w|w
  · have e : (z-off g)/(p-density g) ≤ s := by
      apply le_csInf u
      rintro _ ⟨r,v,t,rfl⟩
      exact bridge h b v w t
    linarith only [(div_le_iff₀ (sub_pos.mpr w)).mp e]
  · rw [w,sub_self,mul_zero,add_zero]
    exact point h b w.ge
  have e : s ≤ (off g-z)/(density g-p) := csInf_le ⟨0,fun _ r => nn _ r⟩ ⟨g,b,w,rfl⟩
  linarith only [(le_div_iff₀ (sub_pos.mpr w)).mp e]

end Rate

#print axioms Rate.point
#print axioms Rate.bridge
#print axioms Rate.on_density
#print axioms Rate.separate
end Bounds86
