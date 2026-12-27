import ErdosGraph3.LatinLoss
import ErdosGraph3.LatinPartner

/-!
# Supersaturation near a Latin square of order eight

Use row pools of size r and column pools of size t. For a pair of
rows i,j given by the Latin square, we count rainbow copies with
poles in their two pools. Only the defects in those two rows appear
in the estimate. There is no balance or symmetry hypothesis here.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical

variable {V : Type*} {L : I → I → I} {i j : I} {f g : J → I}
    {U W : I → Finset V} {r t : ℕ}

def rowCost (c : V → V → I) (L : I → I → I) (W : I → Finset V)
    (i : I) (x : V) := ∑ k, errors c L W i x k

def defects (c : V → V → I) (L : I → I → I) (U W : I → Finset V) (i : I) :=
  ∑ x ∈ U i, rowCost c L W i x

def cost (c : V → V → I) (L : I → I → I) (U W : I → Finset V) :=
  ∑ i, defects c L U W i

theorem two_le (c : V → V → I) (L : I → I → I) (U W : I → Finset V)
    (ne : i ≠ j) : defects c L U W i + defects c L U W j ≤ cost c L U W := by
  have h : ∑ k ∈ ({i,j} : Finset I), defects c L U W k ≤ cost c L U W :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  simpa [ne] using h

variable [Fintype V]

theorem pair_bound (h : Square L) (a : Rectangle L i j f) (b : Rectangle L i j g)
    (sep : ∀ k l, f k ≠ g l) (sz : ∀ z, #(W z) = t)
    (c : V → V → I) (x y : V) :
    2*t^4 ≤ #(copiesAt c x y) + t^3 * (rowCost c L W i x + rowCost c L W j y) := by
  let w := fun z => errors c L W i x z + errors c L W j y z
  have m := Nat.add_le_add (rectangle_bound a sz c x y) (rectangle_bound b sz c x y)
  rw [add_add_add_comm,← mul_add] at m
  have q := charge a b sep w
  have eq : (∑ z, w z) = rowCost c L W i x + rowCost c L W j y := sum_add_distrib
  rw [eq] at q
  rw [two_mul]
  exact m.trans (Nat.add_le_add (add_slices c x y h sep) (Nat.mul_le_mul_left _ q))

def located (c : V → V → I) (A B : Finset V) : ℕ :=
  ∑ p ∈ A ×ˢ B, #(copiesAt c p.1 p.2)

theorem located_le (c : V → V → I) (A B : Finset V) :
    located c A B ≤ totalCopies c :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem block_bound (h : Square L) (a : Rectangle L i j f) (b : Rectangle L i j g)
    (sep : ∀ k l, f k ≠ g l) (rows : ∀ z, #(U z) = r) (cols : ∀ z, #(W z) = t)
    (c : V → V → I) :
    2*r^2*t^4 ≤ located c (U i) (U j) +
      r*t^3 * (defects c L U W i + defects c L U W j) := by
  have m := sum_le_sum (s := U i ×ˢ U j)
    (fun p _ => pair_bound h a b sep cols c p.1 p.2)
  rw [sum_const,smul_eq_mul,card_product,rows,rows,sum_add_distrib,← mul_sum,
    sum_add_distrib,sum_product (U i) (U j) (fun p => rowCost c L W i p.1),
    sum_product (U i) (U j) (fun p => rowCost c L W j p.2)] at m
  simp only [sum_const,smul_eq_mul,rows,← mul_sum] at m
  unfold located defects
  linarith only [m]

theorem near_square (h : Square L) (rows : ∀ z, #(U z) = r) (cols : ∀ z, #(W z) = t)
    (c : V → V → I) :
    2*r^2*t^4 ≤ totalCopies c + r*t^3 * cost c L U W := by
  obtain ⟨i,j,ne,f,g,a,b,sep⟩ := twin h
  exact (block_bound h a b sep rows cols c).trans
    (Nat.add_le_add (located_le _ _ _) (Nat.mul_le_mul_left _ (two_le _ _ _ _ ne)))

theorem rainbow_of_total {c : V → V → I} (p : 0 < totalCopies c) :
    ∃ x y, RainbowAt c x y := by
  by_contra! bad
  have h : totalCopies c = 0 := by
    apply sum_eq_zero
    intro z _
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro S hs
    obtain ⟨ne,h⟩ := copy_iff.mp hs
    exact bad z.1 z.2 ⟨ne,S,h⟩
  exact (Nat.ne_of_gt p) h

theorem near_square_rainbow {c : V → V → I} (h : Square L)
    (rows : ∀ z, #(U z) = r) (cols : ∀ z, #(W z) = t)
    (low : cost c L U W < 2*r*t) : ∃ x y, RainbowAt c x y := by
  apply rainbow_of_total
  have hr : 0 < r := Nat.pos_of_ne_zero fun e => by simp [e] at low
  have ht : 0 < t := Nat.pos_of_ne_zero fun e => by simp [e] at low
  have a := Nat.mul_lt_mul_of_pos_left low (show 0 < r*t^3 by positivity)
  linarith only [a,near_square h rows cols c]

#print axioms near_square
#print axioms near_square_rainbow
end Bounds811.Latin
