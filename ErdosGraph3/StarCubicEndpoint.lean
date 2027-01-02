import ErdosGraph3.StarCubicSixteen
import ErdosGraph3.StarCubicOddTest
import ErdosGraph3.StarConstruction

/-!
# The offset-three endpoint at degree sixteen

A proof of the value at 228 leaves from Alcántara,
github.com/juanfran/erdos-552-cycle-star (1875435),
with modified incidence and sign estimates. The lower
bound uses the characteristic-two column construction.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

lemma interval16 {s y z t : ℝ} {a : ℤ}
    (s0 : 0 ≤ s) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (p : s ≤ 68) (b : 40*s+y ≤ 3470) (w : z ≤ 9*244+5*(2*s))
    (ht : 0 ≤ t) (tm : t^2 = 15) (o : Odd a)
    (e : |16*15^3*t*(a:ℝ) - mainOdd 15 s y z| * t ≤ 162*(244+3)) : False := by
  have l : 3872/1000 ≤ t := by nlinarith only [tm,ht]
  have r : t ≤ 3873/1000 := by nlinarith only [tm,ht]
  have q : |16*15^3*t*(a:ℝ) - mainOdd 15 s y z| ≤ 10400 := by
    have v := (mul_le_mul_of_nonneg_left l
      (abs_nonneg (16*15^3*t*(a:ℝ)-mainOdd 15 s y z))).trans e
    exact le_of_mul_le_mul_right (v.trans (by norm_num)) (by norm_num)
  rw [abs_le] at q
  unfold mainOdd at q
  have lo : -5 < (a:ℝ) := by
    apply lt_of_mul_lt_mul_left _ ht
    linarith only [q,l,s0,y0,z0]
  have hi : (a:ℝ) < -3 := by
    apply lt_of_mul_lt_mul_left _ ht
    linarith only [q,r,p,b,w]
  have i : -5 < a := by exact_mod_cast lo
  have j : a < -3 := by exact_mod_cast hi
  obtain ⟨k,hk⟩ := o
  omega

theorem no_sixteen (h : Near G 15 3) : False := by
  have l := sqrt_nonneg (15:ℝ)
  have e := sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  obtain ⟨a,o,u⟩ := test h (t := √15) (by decide) (by decide) l (by simp)
  have sz : Fintype.card V = 244 := h.size
  have w := third_cap h
  rw [h.three_first (by decide),sz,Nat.cast_ofNat] at w
  rw [sz] at u
  push_cast at u
  exact interval16 (Nat.cast_nonneg _) (second_nonneg G) (third_bound h).1 (heavy16 h)
    (combined16 h) w l e o u

theorem no_244 (g : Thin G) (s : Fintype.card V = 244)
    (i : ∀ x, 16 ≤ G.degree x) : False :=
  no_sixteen (regular g s (by decide) i)

theorem value_228 : ramsey 228 = 244 := by
  apply le_antisymm
  · exact ramsey_upper (d := 16) rfl (fun _ g => no_244 g (Fintype.card_fin _))
  exact column_ramsey (q := 16) (k := 4) (l := 3) (by decide) rfl (by decide)

theorem degree_244 : force4 244 = 16 := by
  apply le_antisymm
  · exact force4_upper fun _ g => no_244 g (Fintype.card_fin _)
  exact column_threshold (q := 16) (k := 4) (l := 4) (by decide) rfl (by decide)

end EvenDegree
#print axioms EvenDegree.no_sixteen
#print axioms EvenDegree.value_228
#print axioms EvenDegree.degree_244
end Bounds552.Cubic
