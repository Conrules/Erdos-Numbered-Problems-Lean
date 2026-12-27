import ErdosGraph3.LatinMoment
import ErdosGraph3.RainbowBiclique

/-!
# Two-sided constraints on the agreement variance

Use the uniform distribution on ordered pairs of distinct vertices.
Let Q denote the variance of L, and B the mean number of monochromatic
triangles through the pair. In an avoiding eight-colouring we have

  5 Q + 12 B >= 7d^2 - 30d - 12,
  8 Q + 16 B <= (d-1)(55d+16).

The statements below clear the common denominator n(n-1).
The lower bound uses the exact diagonal correction in the matching
obstruction. The upper one comes from the Latin square argument.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {x y : V} {d : ℕ}

def spread (c : V → V → I) (d : ℕ) : ℝ :=
  offsum fun x y => (T c x y - d)^2

def triangles (c : V → V → I) : ℝ := offsum fun x y => mono c x y

private theorem walk_mono (c : V → V → I) (x y : V) :
    walks c x y (c x y) (c x y) = mono c x y := by
  have e (z : V) : hit c x z (c x y) * hit c y z (c x y) =
      if same c x y z ∧ c x z = c x y then (1:ℝ) else 0 := by
    unfold hit same
    split_ifs <;> first | norm_num1; done | grind
  simp only [walks,e,sum_boole,mono]

private theorem obstruction (h : Balanced c d) (ne : x ≠ y) (bad : ¬ RainbowAt c x y) :
    16*(d:ℝ)^2 ≤ 6*credit c x y + 5*T c x y^2 + 4*d*T c x y -
      12*(T c x y-1) + 12*mono c x y := by
  have a := trace_barrier (by decide) (by decide)
    (by rintro ⟨_,m⟩; exact bad (from_matching ne m))
    (support c x y) (h.row x y) (h.col x y)
  rw [Fintype.card_fin,complete_energy c ne,walk_mono,complete_trace c ne] at a
  unfold credit T
  push_cast at a
  linarith only [a]

variable [Nonempty V]

private theorem second (h : Balanced c d) :
    offsum (fun x y => T c x y^2) =
      spread c d + Fintype.card V * 8 * (d:ℝ)^3 := by
  have e : spread c d = offsum (fun x y => T c x y ^ 2) -
      2*(d:ℝ)*offsum (T c) + offsum (fun _ _ : V => (d:ℝ)^2) := by
    rw [← offsum_mul,← offsum_sub,← offsum_add]
    unfold spread
    congr 1
    funext x y
    ring
  rw [e,h.off_T,h.off_const,Fintype.card_fin]
  push_cast
  ring

theorem lower_window (h : Balanced c d) (no : ∀ x y, ¬RainbowAt c x y) :
    (Fintype.card V:ℝ)*8*d*(7*(d:ℝ)^2 - 30*d - 12) ≤
      5*spread c d + 12*triangles c := by
  have b := offsum_mono (fun x y ne => obstruction h ne (no x y))
  rw [h.off_const,offsum_add,offsum_sub,offsum_add,offsum_add,offsum_mul,
    offsum_mul,offsum_mul,offsum_mul,offsum_sub,offsum_mul,h.off_credit,
    second h,h.off_T,h.off_const,Fintype.card_fin] at b
  push_cast at b
  unfold triangles
  linarith only [b]

private theorem moment_eq (h : Balanced c d) :
    (moment c:ℝ) = spread c d + 2*triangles c +
      (Fintype.card V:ℝ)*8*d*((d:ℝ)-1)^2 := by
  have e : (moment c:ℝ) = offsum (fun x y => T c x y^2) -
      2*offsum (T c) + offsum (fun _ _ : V => 1) + 2*triangles c := by
    unfold triangles
    rw [← offsum_mul,← offsum_mul,← offsum_sub,← offsum_add,← offsum_add]
    unfold moment offsum
    push_cast
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold T
    ring
  rw [e,second h,h.off_T,h.off_const,Fintype.card_fin]
  push_cast
  ring

theorem upper_window (h : Balanced c d) (pos : 0 < d) (no : ∀ x y, ¬RainbowAt c x y) :
    8*spread c d + 16*triangles c ≤
      (Fintype.card V:ℝ)*8*d*((d:ℝ)-1)*(55*d+16) := by
  have a := Nat.cast_le (α := ℝ) |>.mpr (moment_upper h no)
  push_cast [Nat.cast_sub pos] at a
  linarith only [a,moment_eq h]

#print axioms lower_window
#print axioms upper_window
end Bounds811.Latin
