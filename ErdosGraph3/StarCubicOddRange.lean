import ErdosGraph3.StarCubicOddWindow
import ErdosGraph3.StarCubicEndpoint

/-!
# Offset three between an even and an odd square

For an even degree d=m+1, the method of Alcántara applies
when d lies between an even square and five below the next
odd square. The cubic term and the two incidence estimates
give a short proof down through d=36.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

theorem exclude {t : ℝ} {a : ℤ} {j : ℕ} (ht : 11/2 ≤ t)
    (l : (2*(j : ℝ))^2 ≤ t^2+1) (h : t^2+1+5 ≤ (2*(j : ℝ)+1)^2)
    (ha : Odd a) (w : -t^2-14/5 < t*(a : ℝ) ∧ t*(a : ℝ) < -t^2+t-1/2) :
    False := by
  have p : 0 < t := by linarith
  have u : 2*(j : ℝ)*t ≤ t^2+1/2 := by linarith only [l,sq_nonneg (t-2*j)]
  have v : t^2+14/5 ≤ (2*(j : ℝ)+1)*t := by
    have g : (t^2+14/5)^2 ≤ ((2*(j : ℝ)+1)*t)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/2) ht 2]
    exact le_of_sq_le_sq g (by positivity)
  have lo : -(2*(j : ℤ))-1 < a := by
    have z : -(2*(j : ℝ))-1 < a := by
      apply lt_of_mul_lt_mul_left _ p.le
      linarith only [w.1,v]
    exact_mod_cast z
  have hi : a < -(2*(j : ℤ))+1 := by
    have z : (a : ℝ) < -(2*(j : ℝ))+1 := by
      apply lt_of_mul_lt_mul_left _ p.le
      linarith only [w.2,u]
    exact_mod_cast z
  obtain ⟨b,hb⟩ := ha
  omega

lemma saved (h : Near G m 3) :
    second G ≤ 2*((Fintype.card V:ℝ)-#(heavy G 2))+4*#(hubs G) := by
  have e : (#(fulls G):ℝ) ≤ #(hubs G) := by
    rw [Nat.cast_le]
    apply card_le_card
    intro x i
    have v : 0 < #((gap G).neighborFinset x) := by
      rw [card_neighborFinset_eq_degree,h.missing]; decide
    obtain ⟨a,xa⟩ := card_pos.mp v
    rw [mem_neighborFinset] at xa
    exact mem_filter.mpr ⟨mem_univ _,a,xa,
      fun y g v => (mem_filter.mp i).2 a y xa g v.symm⟩
  have a : (#(actives G):ℝ)+#(heavy G 2) ≤ Fintype.card V := by exact_mod_cast vacant h
  linarith only [layers h,e,a]

theorem no_odd {j : ℕ} (h : Near G m 3) (odd : Odd m) (large : 31 ≤ m)
    (lo : (2*j)^2 ≤ m+1) (hi : m+1+5 ≤ (2*j+1)^2) : False := by
  let t := √(m:ℝ)
  have tm : t^2 = (m:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have p : 0 ≤ t := sqrt_nonneg _
  have ht : 11/2 ≤ t := by
    have l : (31:ℝ) ≤ m := by exact_mod_cast large
    exact le_of_sq_le_sq (by linarith only [tm,l]) p
  have l : (2*(j : ℝ))^2 ≤ t^2+1 := by rw [tm]; exact_mod_cast lo
  have r : t^2+1+5 ≤ (2*(j : ℝ)+1)^2 := by rw [tm]; exact_mod_cast hi
  have n : (Fintype.card V:ℝ) = sizeAt t := by
    rw [h.size,sizeAt,tm]
    push_cast
    ring
  have s := sparse h odd (by omega)
  have k := h.three_hubs (by omega)
  have a := cut h (hubs G) (hubs G) 6 (t+6) (by linarith only [p]) (fun _ i =>
    (h.hubs_bound le_rfl i).trans (by norm_num))
  rw [n,← tm] at s k a
  have z := third_cap h
  rw [h.three_first odd,n] at z
  have y := saved h
  rw [n] at y
  obtain ⟨b,hb,w⟩ := test h odd (by omega) p tm
  rw [n,← tm] at w
  exact exclude ht l r hb (window ht (Nat.cast_nonneg _) (second_nonneg G)
    (third_bound h).1 (heavy_cap ht s) (hub_cap ht k a) y z w)

end EvenDegree
#print axioms EvenDegree.exclude
#print axioms EvenDegree.saved
#print axioms EvenDegree.no_odd
end Bounds552.Cubic
