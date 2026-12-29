import ErdosGraph3.SixFieldPrice

/-!
# Matching a field order to a whole interval of host orders

The prime need only be between 540m and 660m. For all
orders in [160000m²,160500m²], keep all available columns
if they fit, and otherwise use ⌊n/q⌋ columns. The intervals
overlap once m is sufficiently large.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open scoped ENat
variable {n k l q r m : ℕ}

theorem choose_columns (large : 1000 ≤ m) (base : 160000*m^2 ≤ n)
    (lo : 540*m < q) (hi : q ≤ 660*m) :
    ∃ r, 2*r < q ∧ q*r ≤ n ∧ 38640000*m^3 ≤ value q r := by
  rcases le_or_gt (q*((q-1)/2)) n with v|v
  · let r := (q-1)/2
    have p : 269*m ≤ r := by unfold r; omega
    have b : 537*m ≤ 2*r-1 := by omega
    have t : 78004620*m^3 ≤ q*r*(2*r-1) := by
      rw [show 78004620*m^3 = 540*m*(269*m)*(537*m) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul lo.le p) b
    refine ⟨r,by unfold r; omega,v,?_⟩
    unfold value
    omega
  let r := n/q
  have mp : 0 < m := by omega
  have qp : 0 < q := by omega
  have u : r < (q-1)/2 := (Nat.div_lt_iff_lt_mul qp).mpr (by rwa [mul_comm])
  have area : 159800*m^2 ≤ q*r := by
    have e : n%q + q*r = n := Nat.mod_add_div n q
    have a := Nat.mod_lt n qp
    have b : q ≤ 200*m^2 := by nlinarith
    omega
  have z : 159800*m ≤ 660*r := by
    apply le_of_mul_le_mul_right _ mp
    calc
      _ = 159800*m^2 := by ring
      _ ≤ _ := area
      _ ≤ _ := Nat.mul_le_mul_right r hi
      _ = _ := by ring
  have b : 484*m ≤ 2*r-1 := by omega
  have t : 77343200*m^3 ≤ q*r*(2*r-1) := by
    rw [show 77343200*m^3 = 159800*m^2*(484*m) by ring]
    exact Nat.mul_le_mul area b
  refine ⟨r,by omega,Nat.mul_div_le n q,?_⟩
  unfold value
  omega

theorem in_window (large : 1000 ≤ m) (base : 160000*m^2 ≤ n)
    (p : Nat.Prime q) (lo : 540*m < q) (hi : q ≤ 660*m)
    (hk : 5 ≤ k) (hl : (k-1)^2/4 + 1 < l) :
    ((38640000*m^3 : ℕ) : ℕ∞) ≤ minExtremalNumber n k l := by
  obtain ⟨r,c,v,h⟩ := choose_columns large base lo hi
  exact le_trans (by exact_mod_cast h) (lower_prime hk hl p (by omega) c v)

lemma window_cover (base : 160000 * 1000^2 ≤ n) :
    ∃ m, 1000 ≤ m ∧ 160000*m^2 ≤ n ∧ n ≤ 160500*m^2 := by
  let m := Nat.sqrt (n/160000)
  have large : 1000 ≤ m := by
    apply Nat.le_sqrt'.mpr
    rw [Nat.le_div_iff_mul_le (by decide)]
    rwa [mul_comm]
  have u : m^2 ≤ n/160000 := Nat.le_sqrt'.mp le_rfl
  have v : n/160000 < (m+1)^2 := by
    by_contra! bad
    have : m+1 ≤ m := Nat.le_sqrt'.mpr bad
    omega
  have t : 160000*(m+1)^2 ≤ 160500*m^2 := by nlinarith
  exact ⟨m,large,by omega,by omega⟩

#print axioms choose_columns
#print axioms in_window
#print axioms window_cover
end Bounds766.FieldGraph
