import ErdosGraph3.PlaneRepairBound

/-!
# Bounded extra cost for polynomially few misses

For any integer d ≥ 3 one may leave up to n^(1−2/d)
blocks uncovered. All misses can then be repaired with
at most d new points per block. For d = 4 this allows
the square root of n missed blocks.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {r x y z : ℝ}

variable [Fintype L]

theorem Family.discrete (h : Family A n) (a : 3 ≤ d)
    (b : U.card^d*n^2 ≤ n^d) :
    ∃ S : Finset P, (∀ i ∈ U, 1 ≤ hits A S i) ∧ Bounded A S d := by
  let r := 1 + 2*log n/d
  have q : 1 ≤ (n:ℝ) := by exact_mod_cast h.pos
  have j := log_nonneg q
  have u : 0 < r := by unfold r; positivity
  obtain ⟨S,f,c,w⟩ := h.representatives U r
  refine ⟨S,c.1,?_⟩
  intro i
  have e : r*(f i:ℝ) < r*d :=
    (charged_bound w h.pos i).trans_lt (exponential_bound h.pos a b)
  have t : f i < d := by exact_mod_cast lt_of_mul_lt_mul_left e u.le
  exact_mod_cast (charge c i).trans t

theorem Family.upgrade (h : Family A n) (a : 3 ≤ d) (u : Bounded A S x)
    (b : (missed A S).card^d*n^2 ≤ n^d) :
    ∃ T : Finset P, S ⊆ T ∧ Meets A T (x+d) := by
  obtain ⟨V,i,w⟩ := h.discrete a b
  exact ⟨S ∪ V,subset_union_left,fill u w i⟩

theorem Family.square_root (h : Family A n) (u : Bounded A S x)
    (b : (missed A S).card^2 ≤ n) :
    ∃ T : Finset P, S ⊆ T ∧ Meets A T (x+4) := by
  have e : (missed A S).card^4*n^2 ≤ n^4 := by
    rw [show 4 = 2*2 by decide,pow_mul,pow_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b 2)).trans_eq (by ring)
  simpa using h.upgrade (by decide : 3 ≤ 4) u e
#print axioms Family.discrete
#print axioms Family.upgrade
#print axioms Family.square_root
end Bounds1159
