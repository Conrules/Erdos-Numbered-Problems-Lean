import ErdosGraph3.RainbowSquareCells
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős 1178: the shadow of an r-uniform system

Put h = r−2. For a covered pair i,x the set B i x consists
of the other h vertices of its edge. The integer κ bounds the two
directed crossing counts for different edges through i. The estimates
below apply to any system with these elementary properties.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

abbrev mass (A : Finset V) : ℝ := #A

lemma mass_nn (A : Finset V) : 0 ≤ mass A := Nat.cast_nonneg _

def joined (G : SimpleGraph V) (B : V → V → Finset V) (i x z : V) :=
  ∑ y ∈ B i z, unitAt G.Adj x y

structure System (G : SimpleGraph V) (B : V → V → Finset V) (h : ℕ) (κ : ℕ := 1) : Prop where
  degree : ∀ i x, mass (B i x) = h * unitAt G.Adj i x
  swap : ∀ i x, B i x = B x i
  rotate : ∀ i x y, y ∈ B i x ↔ x ∈ B i y
  cross : ∀ ⦃i x z⦄, G.Adj i x → G.Adj i z → z ≠ x → z ∉ B i x →
    joined G B i x z + joined G B i z x ≤ κ

lemma unit_nn (G : SimpleGraph V) (x y : V) : 0 ≤ unitAt G.Adj x y := by
  unfold unitAt
  split <;> simp

lemma unit_le (G : SimpleGraph V) (x y : V) : unitAt G.Adj x y ≤ 1 := by
  unfold unitAt
  split <;> simp

lemma System.bound (b : System G B h κ) (i x : V) : mass (B i x) ≤ h := by
  rw [b.degree]
  exact mul_le_of_le_one_right (by positivity) (unit_le _ _ _)

lemma System.edge (b : System G B h κ) (a : y ∈ B i x) : G.Adj i x := by
  by_contra t
  have p : 0 < mass (B i x) := by exact_mod_cast card_pos.mpr ⟨y,a⟩
  simp [b.degree,unitAt,t] at p

lemma System.third (b : System G B h κ) (i x y : V) : y ∈ B i x ↔ i ∈ B x y := by
  rw [b.swap i x,b.rotate]

lemma System.joined_le (b : System G B h κ) (i x z : V) : joined G B i x z ≤ h := by
  unfold joined
  exact (sum_le_sum (s := B i z) fun y _ => unit_le G x y).trans
    (by simpa [mass] using b.bound i z)

#print axioms System.bound
#print axioms System.edge
#print axioms System.third
#print axioms System.joined_le
end Bounds1178.Energy
