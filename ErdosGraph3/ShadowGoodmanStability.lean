import ErdosGraph3.ShadowGoodmanExpand

/-!
# A finite stability identity for the shadow bound

The loss against the predicted extremal value controls
two nonnegative quantities. One measures the deviation
of the degrees from (n+2)/3, and the other records the
missing cross-pairs in the link count.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

def spread (G : SimpleGraph V) : ℝ :=
  ∑ i, (3*deg G i - (size V+2))^2

def deficit (G : SimpleGraph V) : ℝ := moment G + 2*total G - 4*triangles G

lemma spread_nn (G : SimpleGraph V) : 0 ≤ spread G :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma deficit_nn {H : Finset (Finset V)} (h : BES H) (k : Linear H) :
    0 ≤ deficit (graph H) := by
  have q := sum_le_sum (s := univ) fun i _ => triangle_cap h k i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at q
  unfold deficit moment total triangles
  linarith only [q]

lemma spread_eq (G : SimpleGraph V) :
    spread G = 9*moment G - 6*(size V+2)*total G + size V*(size V+2)^2 := by
  have p (i : V) : (3*deg G i - (size V+2))^2 =
      9*(deg G i)^2 - 6*(size V+2)*deg G i + (size V+2)^2 := by ring
  simp only [spread,p,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,card_univ,total,moment,size]

theorem balance (G : SimpleGraph V) :
    (size V+2)*(3*total G - size V*(size V+2)) + spread G + 3*deficit G =
      -3*surplus G := by
  rw [identity,spread_eq,deficit]
  ring

lemma bound_of {δ : ℝ} (a : -(δ * (size V)^3) ≤ surplus G) (b : 0 ≤ deficit G)
    (p : 0 ≤ δ) :
    3*total G ≤ (1+3*δ)*(size V)^2 + 2*size V := by
  have q : 0 ≤ size V := by unfold size; positivity
  have r := mul_nonneg p (sq_nonneg (size V))
  apply (mul_le_mul_iff_right₀ (show 0 < size V+2 by positivity)).mp
  linarith only [balance G,spread_nn G,b,a,r]

#print axioms spread_nn
#print axioms deficit_nn
#print axioms balance
#print axioms bound_of
end Bounds1178.Goodman
