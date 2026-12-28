import ErdosGraph3.CubeLayerSum
import ErdosGraph3.CubeGateCount

/-!
# The layer criterion as a comparison of integer counts

On each base layer for each unordered pair of directions, compare
the number of squares with both i-edges to the number with neither.
The criterion allows the former count to be positive in both
directions, as long as in at least one direction it is no larger
than the latter count.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem fold (j : V) (g : Finset V → ℝ) :
    (uniform V).E g = (uniform V).E
      (fun x => if j ∈ x then 0 else g x + g (toggle j x)) := by
  let a (x : Finset V) := if j ∈ x then 0 else g x + g (toggle j x)
  have h (x : Finset V) : g x + g (toggle j x) = a x + a (toggle j x) := by
    simp only [a,mem_toggle_self,toggle_twice]
    by_cases u : j ∈ x <;> simp [u,add_comm]
  have t := (uniform V).congr h
  rw [(uniform V).add,(uniform V).add,mean_toggle,mean_toggle] at t
  change _ = (uniform V).E a
  linarith only [t]

variable {n : ℕ} (f : Rules (Fin n)) (k : ℕ) (i j : Fin n)

def doubleAt (x : Finset (Fin n)) :=
  i ∉ x ∧ j ∉ x ∧ x.card = k ∧ f i x = 1 ∧ f i (insert j x) = 1

def holeAt (x : Finset (Fin n)) :=
  i ∉ x ∧ j ∉ x ∧ x.card = k ∧ f i x ≠ 1 ∧ f i (insert j x) ≠ 1

def doubles := (events (doubleAt f k i j)).card
def holes := (events (holeAt f k i j)).card

theorem entry_count (ne : i ≠ j) :
    2^(n : ℕ) * entry f k i j =
      4 * ((doubles f k i j : ℝ) - holes f k i j) := by
  let g (x : Finset (Fin n)) := vote (atWeight k) j x * lower f i x
  have a (x : Finset (Fin n)) :
      (if j ∈ x then 0 else g x + g (toggle j x)) =
      2 * (ind (doubleAt f k i j x) - ind (holeAt f k i j x)) := by
    by_cases u : j ∈ x
    · simp [u,ind,doubleAt,holeAt]
    by_cases v : i ∈ x
    · simp [g,lower,ind,toggle,u,v,doubleAt,holeAt]
    simp only [g,lower,vote,toggle,if_neg u,if_neg v,mem_insert,ne,
      erase_eq_of_notMem u,erase_insert u,atWeight,doubleAt,holeAt]
    by_cases t : x.card = k
    · by_cases b : f i x = 1 <;> by_cases c : f i (insert j x) = 1 <;>
        norm_num [u,v,t,b,c,ind,sign]
    · simp [ind,t]
  have z := (uniform _).congr a
  rw [← fold j g,(uniform _).left,(uniform _).sub] at z
  change (2 : ℝ)^n * (2 * (uniform _).E g) = _
  rw [z]
  unfold doubles holes
  linarith only [show (2 : ℝ)^n * ((uniform _).E (fun x => ind (doubleAt f k i j x))) =
      (events (doubleAt f k i j)).card from by rw [scale_mean,sum_ind_card],
    show (2 : ℝ)^n * ((uniform _).E (fun x => ind (holeAt f k i j x))) =
      (events (holeAt f k i j)).card from by rw [scale_mean,sum_ind_card]]

theorem entry_nonpos_iff (ne : i ≠ j) :
    entry f k i j ≤ 0 ↔ doubles f k i j ≤ holes f k i j := by
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ)^n),mul_zero,entry_count f k i j ne]
  have c : (doubles f k i j : ℝ) ≤ holes f k i j ↔ doubles f k i j ≤ holes f k i j :=
    Nat.cast_le
  rw [← c]
  constructor <;> intro h <;> linarith

end Layer

#print axioms Layer.entry_count
#print axioms Layer.entry_nonpos_iff
end Bounds86
