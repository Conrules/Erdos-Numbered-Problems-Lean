import ErdosGraph3.CubeLayerBudget
import ErdosGraph3.CubeLayerRow
import ErdosGraph3.CubeLayerPeel

/-!
# Paying for exceptions without a uniform per-pair assumption

At base weight k we can bound a signed entry in either orientation
of each pair by an allowance e. We subtract all row allowances,
scaled by a common reciprocal. The remaining row scores are
controlled by the common price list at that weight.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V} {f : Rules V}
  {k D r : ℕ} {i : V} {B : Finset V} {e : V → V → ℝ}

def price (k : ℕ) (i : V) (B : Finset V) := (uniform V).E (cost k i B)

def bill (I : Finset V) (e : V → V → ℝ) (D : ℕ) (i : V) :=
  (∑ j ∈ I, e i j) / (max 1 D : ℕ)

omit [LinearOrder V] [Fintype V] in
theorem bill_nn (h : ∀ j ∈ I, 0 ≤ e i j) (D : ℕ) : 0 ≤ bill I e D i :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem after_bill (nn : ∀ j ∈ I, 0 ≤ e i j) (b : B.card = size D r)
    (g : ∀ j ∈ B, j ∈ I ∧ entry f k i j ≤ e i j) :
    piece f k i - bill I e D i ≤ price k i B := by
  by_cases a : B.card = 0
  · rw [card_eq_zero.mp a]
    exact (sub_le_self _ (bill_nn nn D)).trans (empty f k i)
  have d : (0 : ℝ) < (max 1 D : ℕ) := by positivity
  have u : (∑ j ∈ B, entry f k i j) ≤ B.card * bill I e D i := by
    refine (sum_le_sum (s := B) (fun j hj => (g j hj).2)).trans ?_
    have sb : B ⊆ I := fun j hj => (g j hj).1
    refine (sum_le_sum_of_subset_of_nonneg sb (fun j hj _ => nn j hj)).trans ?_
    have l : ((max 1 D : ℕ) : ℝ) ≤ B.card := by exact_mod_cast (b ▸ size_ge (D := D) (r := r) (b ▸ a) : max 1 D ≤ B.card)
    apply le_trans _ (mul_le_mul_of_nonneg_right l (bill_nn nn D))
    rw [bill,mul_div_cancel₀ _ d.ne']
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (B.card : ℝ))).mp
  unfold price
  linarith only [u,row f k i B]

theorem menu (i : V) (D : ℕ) :
    ∃ A : ℕ → Finset V, (∀ r, i ∉ A r) ∧
      ∀ r < Fintype.card V, (A r).card = size D r := by
  have a (r : ℕ) : ∃ B ⊆ univ.erase i, B.card = min (size D r) (univ.erase i).card :=
    exists_subset_card_eq (min_le_right _ _)
  choose A u h using a
  refine ⟨A,fun r v => (mem_erase.mp (u r v)).1 rfl,?_⟩
  intro r hr
  rw [h,card_erase_of_mem (mem_univ _),card_univ,min_eq_left]
  have v := size_le D r
  omega

theorem cover (nn : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ e i j)
    (w : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → entry f k i j ≤ e i j ∨ entry f k j i ≤ e j i)
    {p : V} {A : ℕ → Finset V} (u : ∀ r, p ∉ A r)
    (h : ∀ r < Fintype.card V, (A r).card = size D r) :
    (∑ i ∈ I, (piece f k i - bill I e D i)) ≤ ∑ r ∈ range I.card, price k p (A r) := by
  refine peel (R := fun i j => entry f k i j ≤ e i j) w (size_le D) ?_
  intro r hr i hi B b ni g
  apply (after_bill (nn i hi) b g).trans_eq
  exact cost_eq ni (u r) (b.trans (h r (hr.trans_le (card_le_univ _))).symm) k

end Layer

#print axioms Layer.after_bill
#print axioms Layer.cover
end Bounds86
