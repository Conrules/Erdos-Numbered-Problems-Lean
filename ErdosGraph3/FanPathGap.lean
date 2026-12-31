import ErdosGraph3.FanPathBound
import ErdosGraph3.FanPathRemoval
import ErdosGraph3.SevenAsymLimit

/-!
# Erdős 766. A strict jump from ten to eleven edges at order eight

The fan gives an upper coefficient (3−√3)/2 for ten edges.
Vertex deletion gives the lower coefficient √2/2 for eleven.
Every constant below the difference therefore works in the
eventual lower bound on the gap.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open scoped ENat Topology
open Filter Real
variable {n : ℕ} {c : ℝ}

lemma upper_ten (n : ℕ) :
    ((minExtremalNumber n 8 10).toNat:ℝ) ≤
      main*n*√(n:ℝ) + 41*n*√(√(n:ℝ)) + 2592*n := by
  obtain ⟨H,_,e⟩ := minimum n (k := 8) (l := 10) (by decide)
  have h : extremalNumber n H ≤ extremalNumber n fan := by
    exact_mod_cast e.le.trans (by_pattern n fan_size)
  rw [← e,ENat.toNat_natCast]
  exact (Nat.cast_le.mpr h).trans (fan_upper n)

lemma ten_eventual (h : main < c) :
    ∀ᶠ n : ℕ in atTop, ((minExtremalNumber n 8 10).toNat:ℝ) < c*n*√(n:ℝ) := by
  have t : Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have r := t.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [t.eventually (eventually_gt_atTop 2592),
    r.eventually (eventually_gt_atTop 42)] with n s v
  change 2592 < √(√(n:ℝ)) at s
  change 42 < (c-main)*√(√(n:ℝ)) at v
  have i := mul_lt_mul_of_pos_right v (show 0 < √(√(n:ℝ)) by linarith)
  rw [mul_assoc (c-main),← sq,sq_sqrt (sqrt_nonneg _)] at i
  have p : main*√(n:ℝ)+41*√(√(n:ℝ))+2592 < c*√(n:ℝ) := by linarith only [s,i]
  have j : 0 < (n:ℝ) := by
    by_contra! w
    rw [le_antisymm w (Nat.cast_nonneg _),sqrt_zero,sqrt_zero] at s
    norm_num at s
  linarith only [upper_ten n,mul_lt_mul_of_pos_right p j]

lemma eleven_eventual (h : c < √2/2) :
    ∀ᶠ n : ℕ in atTop, c*n*√(n:ℝ) ≤ (minExtremalNumber n 8 11).toNat := by
  filter_upwards [Leading.lower_package h] with n u
  obtain ⟨m,v,w,_⟩ := u
  exact v.trans (Leading.to_real (by decide) (w.trans (nine_to_eleven n)))

theorem erdos_766_ten_eleven (h : c < √2/2 - (3-√3)/2) :
    ∀ᶠ n : ℕ in atTop, ((minExtremalNumber n 8 10).toNat:ℝ) + c*n*√(n:ℝ) <
      (minExtremalNumber n 8 11).toNat := by
  obtain ⟨a,u,v⟩ := exists_between (show main < √2/2 - c by unfold main; linarith)
  filter_upwards [ten_eventual u,eleven_eventual (show a+c < √2/2 by linarith)]
    with n lo hi
  linarith only [lo,hi]

theorem gap_size : (731:ℝ)/10000 < √2/2 - (3-√3)/2 := by
  have a : 14142/10000 < √2 := by
    nlinarith [sqrt_nonneg 2,sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have b : 17320/10000 < √3 := by
    nlinarith [sqrt_nonneg 3,sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  linarith

theorem strict : ∀ᶠ n : ℕ in atTop,
    minExtremalNumber n 8 10 < minExtremalNumber n 8 11 := by
  filter_upwards [erdos_766_ten_eleven (c := 0) (by linarith [gap_size])] with n h
  obtain ⟨H,_,e⟩ := minimum n (k := 8) (l := 10) (by decide)
  obtain ⟨J,_,v⟩ := minimum n (k := 8) (l := 11) (by decide)
  rw [← e,← v,ENat.toNat_natCast,ENat.toNat_natCast,zero_mul,zero_mul,add_zero] at h
  rw [← e,← v]
  exact_mod_cast (show extremalNumber n H < extremalNumber n J by exact_mod_cast h)

#print axioms upper_ten
#print axioms ten_eventual
#print axioms eleven_eventual
#print axioms erdos_766_ten_eleven
#print axioms gap_size
#print axioms strict
end Bounds766.Fan
