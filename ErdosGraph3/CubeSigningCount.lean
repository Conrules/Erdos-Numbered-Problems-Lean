import ErdosGraph3.CubeSigningSlack

/-!
# The integer edge count and the two-color inequality

The bound applies to any pair of complementary colors.
For an odd-square construction in the prescribed degree
band there is equality, and no monochromatic square.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Signing

open Bounds86.Weights Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {x : Finset (Fin n)} {f : Word → ℤ}
  {g : Rules (Fin n)} {H : Graph n}

def limit (n r : ℕ) := 2^n*(n+2*r*n+r^2)

theorem account (h : H ≤ cube n) (r : ℕ) :
    (limit n r : ℝ) + 8*(mono H : ℝ) =
    8*r*(H.edgeSet.ncard : ℝ) + 2^n + 2^n*
      (slack r (edgeRule H) + pairs (alternates (edgeRule H)) univ) := by
  have e := congrArg (fun c => (2:ℝ)^n*c) (cost (edge_blind H) r)
  have t := congrArg (fun c => 4*(r:ℝ)*c) (magnitude h)
  unfold limit
  push_cast
  linarith only [e,t,total_count H]

theorem compare (h : H ≤ cube n) (p : n%2 ≠ r%2) :
    8*r*H.edgeSet.ncard + 2^n ≤ limit n r + 8*mono H := by
  have e : 8*r*(H.edgeSet.ncard : ℝ) + 2^n ≤ (limit n r : ℝ) + 8*(mono H : ℝ) := by
    rw [account h]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (add_nonneg (slack_nn p _) (stripes_nn _)))
  exact_mod_cast e

theorem characterize (h : H ≤ cube n) (p : n%2 ≠ r%2) :
    8*r*H.edgeSet.ncard + 2^n = limit n r + 8*mono H ↔
      Short r (edgeRule H) ∧ pairs (alternates (edgeRule H)) univ = 0 := by
  rw [← slack_zero p]
  have e := account h r
  have t := slack_nn p (edgeRule H)
  have u := stripes_nn (edgeRule H)
  constructor
  · intro z
    have eq : 8*r*(H.edgeSet.ncard : ℝ) + 2^n = (limit n r : ℝ) + 8*(mono H : ℝ) := by
      exact_mod_cast z
    have s := (mul_eq_zero.mp (show (2:ℝ)^n*(slack r (edgeRule H) +
        pairs (alternates (edgeRule H)) univ) = 0 by linarith only [eq,e])).resolve_left
          (by positivity)
    constructor <;> linarith only [t,u,s]
  rintro ⟨a,b⟩
  rw [a,b,add_zero,mul_zero,add_zero] at e
  exact_mod_cast e.symm

theorem attain (m : Field (List.replicate n 1) (Band r)) :
    ∃ H : Graph n, H ≤ cube n ∧ OddFaces (edgeRule H) ∧ Short r (edgeRule H) ∧
      mono H = 0 ∧ 8*r*H.edgeSet.ncard + 2^n = limit n r := by
  obtain ⟨g,b,o,t⟩ := realize_field m
  have h := realize_sub b
  have w := total_count (realize b)
  rw [realize_rule,o.total b,sub_self,mul_zero] at w
  have z : mono (realize b) = 0 := by
    exact_mod_cast (show (mono (realize b) : ℝ) = 0 by linarith only [w])
  have e := account h r
  rw [realize_rule,o.stripes,t.exact,z,Nat.cast_zero,mul_zero,add_zero,
    add_zero,mul_zero,add_zero] at e
  exact ⟨_,h,by rw [realize_rule]; exact o,by rw [realize_rule]; exact t,z,
    by exact_mod_cast e.symm⟩

end Signing

#print axioms Signing.account
#print axioms Signing.compare
#print axioms Signing.characterize
#print axioms Signing.attain
end Bounds86
