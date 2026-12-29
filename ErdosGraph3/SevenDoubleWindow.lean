import ErdosGraph3.SevenDoubleSize

/-!
# A lower bound for the minimum at (7,9) for all large orders

Choose two fields independently. For the two-fold expansion,
select the field at one quarter of the host order and double the
number of columns. The size lower bound then increases eightfold.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds766.FieldGraph
open scoped ENat
variable {n m q r : ℕ}

lemma sparse_choice (h : largeOrder ≤ n) :
    ∃ (J : SimpleGraph (Fin n)) (k : ℕ), Sparse J ∧ k ≤ n^2/4 ∧
      k ≤ J.edgeSet.ncard ∧ 3/5*(n:ℝ)*Real.sqrt n ≤ k := by
  obtain ⟨m,q,u,v,w,p,a,b⟩ := field_choice h
  obtain ⟨r,c,d,e⟩ := choose_columns u v a b
  let _ : Fact q.Prime := ⟨p⟩
  have two : (2:ZMod q) ≠ 0 := by
    rw [Ne,← Nat.cast_two,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨J,t,l⟩ := field_order two (r := r) (n := n)
    (by rwa [ZMod.card]) (by rwa [ZMod.card])
  rw [ZMod.card] at l
  exact ⟨J,value q r,t,value_cap (by omega) d,by unfold value; omega,
    (numeric_lower w).trans (by exact_mod_cast e)⟩

lemma four_cover (u : 1000 ≤ m) (w : n/4 ≤ 160500*m^2) :
    3/5*(n:ℝ)*Real.sqrt n ≤ 8*(38640000*(m:ℝ)^3) := by
  have t : (n:ℝ) ≤ 642003*(m:ℝ)^2 := by
    have : 1 ≤ m^2 := by nlinarith
    exact_mod_cast (show n ≤ 642003*m^2 by omega)
  have b : Real.sqrt n ≤ 802*(m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_nonneg (m:ℝ)]⟩
  have d := mul_le_mul t b (Real.sqrt_nonneg _) (by positivity)
  linarith only [d,show 0 ≤ (m:ℝ)^3 by positivity]

theorem corner_all (h : 4*largeOrder ≤ n) :
    3/5*(n:ℝ)*Real.sqrt n ≤ extremalNumber n corner := by
  obtain ⟨m,q,u,v,w,p,a,b⟩ := field_choice (n := n/4) (by omega)
  obtain ⟨r,c,d,e⟩ := choose_columns u v a b
  exact (four_cover u w).trans (by
    exact_mod_cast (Nat.mul_le_mul_left 8 e).trans (corner_rect_prime p c d))

theorem nine_all (h : 4*largeOrder ≤ n) :
    3/5*(n:ℝ)*Real.sqrt n ≤ (minExtremalNumber n 7 9).toNat := by
  obtain ⟨J,k,s,u,v,w⟩ := sparse_choice (n := n) (by omega)
  let m := min k (extremalNumber n corner)
  have d : (m:ℕ∞) ≤ minExtremalNumber n 7 9 :=
    fixed_nine_lower ((min_le_left ..).trans u) s (Fintype.card_fin n).le
      ((min_le_left ..).trans v) (min_le_right ..)
  obtain ⟨H,_,e⟩ := minimum n (k := 7) (l := 9) (by decide)
  have z : m ≤ extremalNumber n H := by exact_mod_cast d.trans e.ge
  rw [← e,ENat.toNat_natCast]
  have q : 3/5*(n:ℝ)*Real.sqrt n ≤ m := by
    rw [show m = min k (extremalNumber n corner) from rfl,Nat.cast_min]
    exact le_min w (corner_all h)
  exact q.trans (by exact_mod_cast z)

#print axioms sparse_choice
#print axioms corner_all
#print axioms nine_all
end Bounds766.Seven
