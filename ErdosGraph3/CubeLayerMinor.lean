import ErdosGraph3.CubeLayerCount

/-!
# The smaller signed surplus on each unordered pair

The natural differences truncate at zero. We pay for only the
smaller of the two surpluses, with a deterministic tie break.
Thus a pair with just one positive surplus costs nothing.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

variable {n : ℕ} (f : Rules (Fin n)) (k : ℕ) (i j : Fin n)

def gap := doubles f k i j - holes f k i j

def fee :=
  if gap f k i j < gap f k j i ∨ (gap f k i j = gap f k j i ∧ i < j)
  then gap f k i j else 0

def minor := if i < j then min (gap f k i j) (gap f k j i) else 0

def mass := ∑ k ∈ range (n+1), ∑ i, ∑ j, minor f k i j

def allowance := 4 * (fee f k i j : ℝ) / 2^n

theorem fee_pair : fee f k i j + fee f k j i = minor f k i j + minor f k j i := by
  by_cases a : i = j
  · simp [fee,minor,a]
  unfold fee minor
  split_ifs <;> omega

theorem fee_total : (∑ k ∈ range (n+1), ∑ i, ∑ j, fee f k i j) = mass f := by
  apply sum_congr rfl
  intro l _
  have t := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => fee_pair f l i j
  simp only [sum_add_distrib] at t
  rw [sum_comm (f := fun i j => fee f l j i),sum_comm (f := fun i j => minor f l j i)] at t
  omega

theorem allowance_total : (2 : ℝ)^n * total univ (allowance f) = 4 * mass f := by
  rw [← fee_total]
  simp only [total,Fintype.card_fin,mul_sum,allowance,mul_div_cancel₀ _
    (by positivity : (2 : ℝ)^n ≠ 0),Nat.cast_sum]

theorem allowance_le (ne : i ≠ j) (a : fee f k i j = gap f k i j) :
    entry f k i j ≤ allowance f k i j := by
  rw [allowance,a,le_div_iff₀' (by positivity),entry_count f k i j ne]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sub_le_iff_le_add]
  unfold gap
  exact_mod_cast (show doubles f k i j ≤ doubles f k i j - holes f k i j + holes f k i j by omega)

theorem allowance_cover : Covered univ f (allowance f) := by
  intro k i _ j _ ne
  by_cases t : gap f k i j < gap f k j i ∨ (gap f k i j = gap f k j i ∧ i < j)
  · exact .inl (allowance_le f k i j ne (if_pos t))
  · exact .inr (allowance_le f k j i ne.symm (if_pos (by omega)))

theorem scaled (b : Blind univ f) {D : ℕ} (p : 0 < D) :
    D * ((2 : ℝ)^n * ((∑ i, bias f i) - (2 * Real.sqrt (2*n-1) + 2*D))) ≤
      4 * mass f := by
  have a := (allowance_cover f).sum b
    (fun _ _ _ _ _ => by unfold allowance; positivity) D
  rw [card_univ,Fintype.card_fin,max_eq_right p] at a
  rw [← allowance_total,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← le_div_iff₀' (by positivity : 0 < (D : ℝ)),sub_le_iff_le_add,add_comm]
  exact a

end Layer

#print axioms Layer.allowance_total
#print axioms Layer.allowance_cover
#print axioms Layer.scaled
end Bounds86
