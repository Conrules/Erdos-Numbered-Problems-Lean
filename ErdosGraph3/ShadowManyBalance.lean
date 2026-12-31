import ErdosGraph3.ShadowManyCap

/-!
# Separate parameters for the two crossing estimates

The bound on individual pairs of link blocks enters the
energy term through κ/(2h). Only the aggregate triangle
estimate enters through the parameter c.
-/

noncomputable section
namespace Bounds1178.Many
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks
open scoped Classical

open Rows Cliques

variable {V : Type} [Fintype V] {H E F : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {W : V → V → ℝ} {b c ε δ : ℝ}

def critical (h κ : ℕ) (c : ℝ) :=
  (c + Energy.rate h κ) / (side h+1)

lemma critical_nn (h κ : ℕ) (p : 0 ≤ c) : 0 ≤ critical h κ c := by
  have := side_pos h
  unfold critical Energy.rate
  positivity

lemma critical_mul (h κ : ℕ) (c : ℝ) :
    (side h+1) * critical h κ c = c + Energy.rate h κ := by
  have := side_pos h
  rw [critical,mul_div_cancel₀ _ (by positivity)]

lemma absorb (a : Shape H h) (k : Linear H h) (u : Cap H h c)
    (w : Estimates (graph H) h κ δ W) (m : 0 < Energy.order V)
    (p : 0 ≤ b) (q : b*(Energy.order V)^2 ≤ total (graph H)) :
    (side h+1)*(b-critical h κ c)*moment (graph H) ≤
      cost h b*δ*(Energy.order V)^3 + (side h)^2*(Energy.order V)^2 := by
  have s := side_pos h
  have C := mul_le_mul_of_nonneg_left w.linear
    (show 0 ≤ (side h+1)*b by positivity)
  have d := mul_le_mul_of_nonneg_left (large m p q).1
    (show 0 ≤ (side h+1)*b by positivity)
  have e := mul_le_mul_of_nonneg_left w.triangle s.le
  have f := mul_le_mul_of_nonneg_left (total_le (graph H)) (sq_nonneg (side h))
  have g := congrArg (fun z => z * moment (graph H)) (critical_mul h κ c)
  unfold cost
  unfold Cap at u
  linarith only [lower a k W b,C,d,e,w.square,u,f,g]

lemma exclude_dense (a : Shape H h) (k : Linear H h) (u : Cap H h c)
    (w : Estimates (graph H) h κ δ W) (m : 0 < Energy.order V)
    (d : 0 ≤ c) (p : critical h κ c < b)
    (q : (side h)^2 < ((side h+1)*(b-critical h κ c)*b^2 - cost h b*δ)*Energy.order V) :
    total (graph H) < b*(Energy.order V)^2 := by
  by_contra! r
  have t := (critical_nn h κ d).trans p.le
  have z := absorb a k u w m t r
  have s := side_pos h
  have v : 0 < b-critical h κ c := sub_pos.mpr p
  have g := mul_le_mul_of_nonneg_left (large m t r).2
    (show 0 ≤ (side h+1)*(b-critical h κ c) by positivity)
  linarith only [z,g,mul_lt_mul_of_pos_right q (pow_pos m 2)]

#print axioms critical_mul
#print axioms absorb
#print axioms exclude_dense
end Bounds1178.Many
