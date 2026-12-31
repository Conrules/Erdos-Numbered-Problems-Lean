import ErdosGraph3.SkewChoiceAverage
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A single group selection

After choosing t vertices keep at least c others, provided
the initial set is large enough for the stated binomial ratio.
-/

noncomputable section
namespace Bounds563.Select
open Finset SimpleGraph Real Bounds563
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

def price (t w : ℕ) : ℝ := 4 * 2^t / (t.choose w:ℝ)

lemma price_one (h : w ≤ t) : 1 ≤ price t w := by
  have f : (t.choose w:ℝ) ≤ 2^t := by exact_mod_cast Nat.choose_le_two_pow t w
  have p : 0 < (t.choose w:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  exact (one_le_div p).mpr (by linarith only [p,f])

lemma select (h : #S ≤ 2 * #(eligible G S)) (p : w ≤ t)
    (a : 0 < t) (b : 4*(t:ℝ)^2 ≤ c) (e : c * price t w ≤ #S) :
    ∃ A ⊆ S, #A = t ∧ ∃ B ⊆ S, Disjoint A B ∧ c ≤ #B ∧
      ∀ x ∈ B, #(near G x A) ≤ w := by
  have f : 0 < c := lt_of_lt_of_le (by positivity) b
  have j := (le_mul_of_one_le_right f.le (price_one p)).trans e
  have k : 0 < #S := Nat.cast_pos.mp (f.trans_le j)
  have u : 4*t^2 ≤ #S := by exact_mod_cast b.trans j
  obtain ⟨A,l,v⟩ := retained h k u p
  obtain ⟨g,r⟩ := mem_powersetCard.mp l
  let B := keep G S A w
  refine ⟨A,g,r,B,(filter_subset _ _).trans (filter_subset _ _),
    Finset.disjoint_left.mpr (fun _ i y => (mem_filter.mp y).2.1 i),
    ?_,fun _ i => (mem_filter.mp i).2.2⟩
  have q : 0 < (t.choose w:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos p)
  have z : (#S:ℝ) * t.choose w ≤ 4 * 2^t * (#B:ℝ) := by exact_mod_cast v
  rw [price,←mul_div_assoc,div_le_iff₀ q] at e
  apply le_of_mul_le_mul_left _ (show 0 < 4*(2:ℝ)^t by positivity)
  linarith only [e,z]
#print axioms price_one
#print axioms select
end Bounds563.Select
