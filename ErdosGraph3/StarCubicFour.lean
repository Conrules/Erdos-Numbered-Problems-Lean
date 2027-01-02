import ErdosGraph3.StarCubicFourCount
import ErdosGraph3.StarCubicThirdLower

/-!
# Every even m at least four, including the 24-vertex case

Moving the principal eigenvalue to −1 gives an even sign
sum. The cubic polynomial with its two-sided error bound
forces this integer strictly between −4 and −2. This
gives a spectral proof at 19 leaves, a known exact value.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


theorem no_frame_four (h : Frame G 4) : False := by
  have sz : Fintype.card V = 24 := h.size
  have ev : Even (Fintype.card V) := by rw [sz]; decide
  obtain ⟨c,hc,r⟩ := h.toNear.parameter (p := -1) (by norm_num)
  have sh : (shift G c).IsHermitian := isHermitian_iff_isSymm.mpr (shift_sym G c)
  have u := h.toNear.shift_sq r
  rw [Nat.cast_ofNat] at u
  obtain ⟨a,ha,b⟩ := small_count sh u h.missing ev
  have f := h.first_trace
  rw [first] at f
  rw [mix4,shift_trace,h.toNear.shift_one,h.toNear.shift_two,shift_three h.toNear,
    h.toNear.missing_two,hc,f,← second,h.second_exact,sz] at b
  have z := h.third_discount
  have l := h.third_lower
  have i := card_le_univ (solids G)
  rw [sz] at i z l
  have j : (#(solids G):ℝ) ≤ 24 := by exact_mod_cast i
  rw [abs_le] at b
  push_cast at b z l
  have lo : (-4:ℝ) < a := by
    linarith only [b,l,Nat.cast_nonneg (α := ℝ) (#(solids G))]
  have hi : (a:ℝ) < -2 := by linarith only [b,z,j]
  have l' : -4 < a := by exact_mod_cast lo
  have r' : a < -2 := by exact_mod_cast hi
  obtain ⟨k,hk⟩ := ha
  omega

theorem no_frame_all (h : Frame G m) (ev : Even m) (l : 4 ≤ m) : False := by
  by_cases e : m = 4
  · subst m
    exact no_frame_four h
  apply no_frame_even h ev
  obtain ⟨k,hk⟩ := ev
  omega

theorem impossible (ev : Even m) (l : 4 ≤ m) (sz : Fintype.card V = m^2+m+4)
    (g : Thin G) (f : ∀ x, m+1 ≤ G.degree x) : False := by
  have h : Near G m 3 := regular g (by rw [sz];ring) (by omega) f
  obtain ⟨w⟩ := frame h ev (by omega)
  exact no_frame_all w ev l

theorem star_all (ev : Even m) (l : 4 ≤ m) :
    ramsey (m^2+3) ≤ m^2+m+4 :=
  ramsey_upper (d := m+1) (by omega) fun _ g f =>
    impossible ev l (Fintype.card_fin _) g f

theorem degree_all (ev : Even m) (l : 4 ≤ m) :
    force4 (m^2+m+4) ≤ m+1 :=
  force4_upper fun _ g f => impossible ev l (Fintype.card_fin _) g f

theorem cycle_all (ev : Even m) (l : 4 ≤ m) (sz : Fintype.card V = m^2+m+4)
    (f : ∀ x, m+1 ≤ G.degree x) : cycleGraph 4 ⊑ G := by
  by_contra w
  exact impossible ev l sz (thin_of_no_cycle w) f

theorem value_19 : ramsey 19 = 24 :=
  le_antisymm (star_all (m := 4) (by decide) le_rfl)
    (Rows.lower (q := 5) (d := 4)
      ((isPrimePow_nat_iff _).mpr ⟨5,1,by decide,by decide,rfl⟩)
      (by decide) (by decide) (by decide))
#print axioms no_frame_four
#print axioms star_all
#print axioms degree_all
#print axioms cycle_all
#print axioms value_19
end Bounds552.Cubic
