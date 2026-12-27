import ErdosGraph3.OctetMain
import ErdosGraph3.OctetBlockers

/-!
# Supersaturation in an eight-row array

For each of the 28 unordered pairs count four-element sets of
columns using all eight colours. Sum these counts. A deficit
of r in the inequality necessary for avoiding all such sets
forces at least r⁴ / (16⁴ · 420³) copies.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {X : I → V → I} {U : Finset V} {d m : ℕ}

def rectangles (X : I → V → I) (U : Finset V) :=
  ∑ p ∈ pairs, #(copies (X p.1) (X p.2) U)

theorem hitting_sum {B : I × I → Finset V} {N : I × I → ℕ}
    (hit : ∀ p ∈ pairs, #(B p)^4 ≤ 15^3 * N p) :
    bans B ^ 4 ≤ 420^3 * ∑ p ∈ pairs, N p := by
  have lo := fourth (fun p => #(B p)) pairs
  rw [pair_count] at lo
  have hi := sum_le_sum hit
  rw [← mul_sum] at hi
  apply lo.trans
  exact (Nat.mul_le_mul_left (28^3) hi).trans (by rw [← mul_assoc]; exact le_rfl)

theorem fourth_bound {r H N : ℕ} (lo : r ≤ 16*H) (hi : H^4 ≤ 420^3*N) :
    r^4 ≤ 16^4 * 420^3 * N := by
  apply (Nat.pow_le_pow_left lo 4).trans
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ hi

theorem rectangle_count (ha : ∀ i, cap (X i) U d) (hm : 8*d ≤ #U+m) :
    (d - (16*collisions X U + 232*m))^4 ≤ 16^4 * 420^3 * rectangles X U := by
  choose B _ h ht using fun p : I × I => blockers (X p.1) (X p.2) U
  have lo : d ≤ 16 * (collisions X U + bans B) + 232*m := by
    by_contra! small
    obtain ⟨i,j,_,hr⟩ := rectangular ha hm small
    exact h (i,j) hr
  apply fourth_bound (H := bans B) (by omega)
  exact hitting_sum (N := fun p => #(copies (X p.1) (X p.2) U)) fun p _ => ht p

theorem permutation_count (hu : #U = 8*d) (ha : ∀ i t, #{z ∈ U | X i z = t} = d)
    (hp : ∀ z ∈ U, Function.Injective (fun i => X i z)) :
    d^4 ≤ 16^4 * 420^3 * rectangles X U := by
  have hz : collisions X U = 0 := by
    refine sum_eq_zero fun p h => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact (in_pairs.mp h).ne (hp z hz he)
  have lo := rectangle_count (X := X) (d := d) (m := 0) (U := U)
    (fun i t => (ha i t).le) (by omega)
  simpa [hz] using lo

#print axioms hitting_sum
#print axioms rectangle_count
#print axioms permutation_count
end Bounds811.Octet
