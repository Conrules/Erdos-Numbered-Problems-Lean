import ErdosGraph3.ShadowCliqueCap
import ErdosGraph3.ShadowCliqueLower

/-!
# Combining the clique lower bound and link upper bound

Write s = r−1 and τ = 1/(2(r−2)). At any trial density
b no larger than the ordered shadow density, the loss
term in the inequality is ((s+1)b−1/s−τ) times the degree
second moment. This yields the threshold (1/s+τ)/(s+1).
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

def threshold (h : ℕ) := ((side h)⁻¹ + Energy.rate h) / (side h+1)

def cost (h : ℕ) (b : ℝ) := 2*side h + 1 + 2*(side h+1)*b

lemma threshold_pos (h : ℕ) : 0 < threshold h := by
  have := side_pos h
  unfold threshold Energy.rate
  positivity

lemma threshold_mul (h : ℕ) :
    (side h+1) * threshold h = (side h)⁻¹ + Energy.rate h := by
  have := side_pos h
  rw [threshold,mul_div_cancel₀ _ (by positivity)]

lemma large (m : 0 < Energy.order V) (p : 0 ≤ b)
    (q : b*(Energy.order V)^2 ≤ total G) :
    b*Energy.order V*total G ≤ moment G ∧ b^2*(Energy.order V)^3 ≤ moment G := by
  have t := mul_le_mul_of_nonneg_right q
    (show 0 ≤ total G from sum_nonneg fun x _ => deg_nn G x)
  have u : b*Energy.order V*total G ≤ moment G := by
    apply (mul_le_mul_iff_right₀ m).mp
    linarith only [t,total_sq G]
  exact ⟨u,by linarith only [u,mul_le_mul_of_nonneg_left q (mul_nonneg p m.le)]⟩

theorem balance (a : Free H h) (k : Linear H h)
    (w : Estimates (graph H) h 1 δ W) (m : 0 < Energy.order V)
    (p : 0 ≤ b) (q : b*(Energy.order V)^2 ≤ total (graph H)) :
    (side h+1)*(b-threshold h)*moment (graph H) ≤
      cost h b*δ*(Energy.order V)^3 + (side h)^2*(Energy.order V)^2 := by
  have s := side_pos h
  have c := mul_le_mul_of_nonneg_left w.linear
    (show 0 ≤ (side h+1)*b by positivity)
  have d := mul_le_mul_of_nonneg_left (large m p q).1
    (show 0 ≤ (side h+1)*b by positivity)
  have e := mul_le_mul_of_nonneg_left w.triangle s.le
  have f := mul_le_mul_of_nonneg_left (total_le (graph H)) (sq_nonneg (side h))
  have g := congrArg (fun z => z * moment (graph H)) (threshold_mul h)
  unfold cost
  linarith only [lower a.shape k W b,c,d,e,w.square,cap a k,f,g]

#print axioms threshold_pos
#print axioms threshold_mul
#print axioms large
#print axioms balance
end Bounds1178.Cliques
