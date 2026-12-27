import ErdosGraph3.OctetAggregate
import ErdosGraph3.LatinWindow

/-!
# A lower moment bound allowing forbidden middle vertices

Keep the exact diagonal correction from the colour of the
edge joining the poles. This gives a lower bound on the total
size of any family of bans hitting all copies, in terms of the
agreement variance and the monochromatic triangle count.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical
open Bounds811.Latin

variable {V : Type*} [Fintype V] {c : V → V → I} {x y : V} {d : ℕ}

private theorem closed_walk (c : V → V → I) (x y : V) :
    walks c x y (c x y) (c x y) = mono c x y := by
  have e (z : V) : hit c x z (c x y) * hit c y z (c x y) =
      if Latin.same c x y z ∧ c x z = c x y then (1:ℝ) else 0 := by
    unfold hit Latin.same
    split_ifs <;> first | norm_num1; done | grind
  simp only [walks,e,sum_boole,mono]

theorem obstructed (h : Balanced c d) (ne : x ≠ y) {U : Finset V}
    (no : ¬ Avoiding c x y U) :
    16*(d:ℝ)^2 ≤ 6*credit c x y + 5*T c x y^2 + 4*d*T c x y -
      12*(T c x y-1) + 12*mono c x y + 16*d*(#U:ℝ) := by
  have q := kept_bounds c x y U
  have p : ¬ ∃ P : (palette (mute c U) x y).Subgraph, P.IsPerfectMatching := by
    rintro ⟨P,hp⟩
    exact no (avoiding_of_muted (from_matching ne hp))
  have a := trace_missing (by decide) (by decide) p (kept_support c x y U)
    (h.row x y) (h.col x y) (fun i j => (q i j).1) (fun i j => (q i j).2)
  rw [Fintype.card_fin,complete_energy c ne,closed_walk,complete_trace c ne] at a
  have z := mul_le_mul_of_nonneg_left (missing_card c x y U)
    (show 0 ≤ 16*(d:ℝ) by positivity)
  unfold credit T
  push_cast at a
  linarith only [a,z]

variable [Nonempty V]

theorem second_moment (h : Balanced c d) :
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

theorem moment_cost (h : Balanced c d) (B : V → V → Finset V)
    (no : ∀ x y, ¬ Avoiding c x y (B x y)) :
    (Fintype.card V:ℝ)*8*d*(7*(d:ℝ)^2 - 30*d - 12) ≤
      5*spread c d + 12*triangles c + 16*d*offsum (fun x y => (#(B x y):ℝ)) := by
  have b := offsum_mono (fun x y ne => obstructed h ne (no x y))
  rw [h.off_const,offsum_add,offsum_add,offsum_sub,offsum_add,offsum_add,offsum_mul,
    offsum_mul,offsum_mul,offsum_mul,offsum_sub,offsum_mul,offsum_mul,h.off_credit,
    second_moment h,h.off_T,h.off_const,Fintype.card_fin] at b
  push_cast at b
  unfold triangles
  linarith only [b]

#print axioms obstructed
#print axioms second_moment
#print axioms moment_cost
end Bounds811.Octet
