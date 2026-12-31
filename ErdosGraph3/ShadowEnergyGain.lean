import ErdosGraph3.ShadowEnergyRepresent

/-!
# The change in the quadratic score

Shift the means by a multiple of the column multiplicity
on the selected rows. Only the current values on the
support of the shift can affect the gain.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

def changeBy (u w : V → ℝ) (r : ℝ) (y : V) := u y - r*w y

def gain (G : SimpleGraph V) (h κ : ℕ) (u w : V → ℝ) (r : ℝ) (x : V) :=
  score G h κ (changeBy u w r) x - score G h κ u x

lemma gain_eq (G : SimpleGraph V) (h κ : ℕ) (S : Finset V) (u w : V → ℝ) (r : ℝ) :
    ∑ x ∈ S, gain G h κ u w r x =
      2*r*(mass S*(∑ y, w y * u y) - (∑ y, w y * col G S y)) -
        r^2*mass S*(∑ y, (w y)^2) := by
  simp only [gain,sum_sub_distrib,total_score]
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold changeBy; ring

lemma gain_same (a : ∀ y, w y ≠ 0 → v y = u y) :
    gain G h κ v w r x = gain G h κ u w r x := by
  simp only [gain,score,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases t : w y = 0
  · simp [entry,changeBy,t]
  simp only [entry,changeBy,a y t]

lemma System.load_sum (b : System G B h κ) (p : 1 ≤ h)
    (m : ∀ x ∈ S, G.Adj i x) (e : ∀ x ∈ S, 2*(h:ℝ)^2*r < load B h κ u i x) :
    ((κ:ℝ)/2 + 2*(h:ℝ)^2*r)*mass S ≤ ∑ y, times B i S y * u y := by
  rw [← count_weight]
  have d (x : V) (t : x ∈ S) : (κ:ℝ)/2 + 2*(h:ℝ)^2*r ≤ ∑ y ∈ B i x, u y := by
    have a := e x t
    rw [b.load_eq p,unitAt,if_pos (m x t)] at a
    linarith only [a]
  exact le_trans (by rw [sum_const,nsmul_eq_mul,mul_comm]) (sum_le_sum d)

#print axioms gain_eq
#print axioms gain_same
#print axioms System.load_sum
end Bounds1178.Energy
