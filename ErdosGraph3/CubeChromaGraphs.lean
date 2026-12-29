import ErdosGraph3.CubeChromaRecursion

/-!
# The finite lower bound for monochromatic squares

Use the two complementary subgraphs H and Qₙ ∖ H. At a fixed
signed average degree b the number of monochromatic squares
is at least 2ⁿ(b²−n)/8. This extends the two-color square-free
bias bound to a supersaturation inequality.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Chroma

open Bounds86.Shape Bounds86.Dense

variable {n m : ℕ} {f g : Rules (Fin n)} {i j : Fin n} {x : Finset (Fin n)}
  {b u v : ℝ}

variable {H K : Graph n}

def mono (H : Graph n) := squareCount H + squareCount (cube n \ H)

theorem other_rule (H : Graph n) : edgeRule (cube n \ H) = other (edgeRule H) := by
  funext i x
  have t : edgeRule (cube n \ H) i x = 1 ↔ other (edgeRule H) i x = 1 := by
    rw [other_one,edge_iff,SimpleGraph.sdiff_adj,and_iff_right (edge_iff.mp (cube_one i x)),
      ne_eq,edge_iff]
  exact (show ∀ u v : ZMod 2, (u = 1 ↔ v = 1) → u = v by decide) _ _ t

theorem mass_other (f : Rules (Fin n)) : mass f + mass (other f) = n := by
  have e (x) : height (other f) x = -1 * height f x := by
    simp only [height,other,sign_other,sum_neg_distrib,neg_one_mul]
  have w := (uniform _).congr e
  rw [mean_height,(uniform _).left,mean_height] at w
  linarith only [w]

theorem magnitude (h : H ≤ cube n) :
    2 * (H.edgeSet.ncard : ℝ) = 2^n * mass (edgeRule H) := by
  rw [mass,presence,edge_count h]

theorem single_count (H : Graph n) :
    8*(squareCount H : ℝ) = 2^n * (area (edgeRule H) - mass (edgeRule H)) := by
  rw [← square_identity,area_eq (edge_blind H)]
  ring

theorem total_count (H : Graph n) :
    8*(mono H : ℝ) = 2^n * (area (edgeRule H) + area (other (edgeRule H)) - n) := by
  rw [mono,Nat.cast_add,mul_add,single_count,single_count,other_rule]
  linarith only [congrArg (fun x => (2:ℝ)^n*x) (mass_other (edgeRule H))]

theorem lower (h : H ≤ cube n)
    (e : (2:ℝ)^n*(n+b) ≤ 4*(H.edgeSet.ncard : ℝ)) (p : 0 ≤ b) :
    2^n * (b^2 - n) ≤ 8*(mono H : ℝ) := by
  have w : (2:ℝ)^n*b ≤ 2^n*(2*mass (edgeRule H) - n) := by
    linarith only [e,magnitude h]
  have u := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^n)).mp w
  rw [total_count]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub ((pow_le_pow_left₀ p u 2).trans (bound (edge_blind H))) le_rfl

theorem Model.graph (t : Model n b u v) :
    ∃ H : Graph n, H ≤ cube n ∧
      4*(H.edgeSet.ncard : ℝ) = 2^n*(n+b) ∧
      8*(squareCount H : ℝ) = 2^n*(u-(n+b)/2) ∧
      8*(mono H : ℝ) = 2^n*(u+v-n) := by
  obtain ⟨f,r⟩ := t
  obtain ⟨p,s,w⟩ := r.counts
  refine ⟨realize r.blind,realize_sub _,?_,?_,?_⟩
  · have e := magnitude (realize_sub r.blind)
    rw [realize_rule] at e
    linarith only [e,congrArg (fun x => (2:ℝ)^n*x) p]
  · rw [single_count,realize_rule,s]
    congr 2
    linarith only [p]
  rw [total_count,realize_rule,s,w]

end Chroma

#print axioms Chroma.other_rule
#print axioms Chroma.total_count
#print axioms Chroma.lower
#print axioms Chroma.Model.graph
end Bounds86
