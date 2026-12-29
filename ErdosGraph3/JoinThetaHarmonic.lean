import ErdosGraph3.JoinThetaPairs

/-!
# A harmonic weight for each end of an edge

The sum of inverse degrees over incident edges charges at
most one unit per vertex. At degree d retain the fraction
(d−m)₊/d in each factor.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

variable [Fintype V]

lemma inverse_row (G : SimpleGraph V) (x : V) (B : Finset V) :
    (∑ y ∈ B, if G.Adj x y then (D G x:ℝ)⁻¹ else 0) ≤ 1 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : #(B.filter (G.Adj x)) ≤ D G x := card_le_card
    fun _ a => mem_ns.mpr (mem_filter.mp a).2
  rcases Nat.eq_zero_or_pos (D G x) with e|e
  · simp [e]
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast h

theorem inverse_left (G : SimpleGraph V) (A B : Finset V) :
    ∑ p ∈ box G A B, (D G p.1:ℝ)⁻¹ ≤ #A := by
  rw [box_rows G A B (fun x _ => (D G x:ℝ)⁻¹)]
  exact (sum_le_sum fun x _ => inverse_row G x B).trans_eq (by simp)

theorem inverse_right (G : SimpleGraph V) (A B : Finset V) :
    ∑ p ∈ box G A B, (D G p.2:ℝ)⁻¹ ≤ #B := by
  rw [box_flip G A B (fun _ y => (D G y:ℝ)⁻¹)]
  exact inverse_left ..

def share (d m : ℕ) := ((d-m:ℕ):ℝ)*(d:ℝ)⁻¹

lemma share_range (d m : ℕ) : 0 ≤ share d m ∧ share d m ≤ 1 := by
  unfold share
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos d with e|e
  · simp [e]
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast Nat.sub_le ..

lemma share_pay (h : 0 < n) (m : ℕ) : (1:ℝ) ≤ share n m + m*(n:ℝ)⁻¹ := by
  rw [share,← add_mul,← div_eq_mul_inv,one_le_div (by positivity)]
  exact_mod_cast (show n ≤ n-m+m by omega)

lemma share_pair (p : 0 < n) (q : 0 < k) (m : ℕ) :
    (1:ℝ) ≤ share n m * share k m + m*(n:ℝ)⁻¹ + m*(k:ℝ)⁻¹ := by
  have a := (share_range n m).2
  have b := (share_range k m).2
  nlinarith only [share_pay p m,share_pay q m,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma share_cube (n k m : ℕ) :
    (share n m * share k m)^3 ≤ (((n-m)*(k-m):ℕ):ℝ) * (n:ℝ)⁻¹ * (k:ℝ)⁻¹ := by
  have a := share_range n m
  have b := share_range k m
  have w := mul_le_one₀ a.2 b.1 b.2
  apply (pow_le_of_le_one (mul_nonneg a.1 b.1) w (by decide : 3 ≠ 0)).trans_eq
  simp only [share,Nat.cast_mul]
  ring

#print axioms inverse_left
#print axioms inverse_right
#print axioms share_pair
#print axioms share_cube
end Bounds766.Join
