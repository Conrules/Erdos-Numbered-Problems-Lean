import ErdosGraph3.NormPairField

/-!
# The cost of removing loops

For fixed second coordinate at most p+1 choices of the first
coordinate can contribute a loop, by a root count. In
characteristic two the diagonal contributes no loops.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {K I : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {p q n r : ℕ}

open Polynomial
variable (p : ℕ) [Fact p.Prime] [CharP K p] [Fintype K]

abbrev fiber (p : ℕ) (x : K) := univ.filter (fun y : K => y^(p+1) = x)

omit [Fintype K] in
lemma power (x : K) : N (frobenius K p) x = x^(p+1) := by
  rw [N,frobenius_def,pow_succ']

omit [Fact p.Prime] [CharP K p] in
lemma fiber_le (x : K) : #(fiber p x) ≤ p+1 := by
  have h : fiber p x ⊆ (nthRoots (p+1) x).toFinset := by
    intro y i
    exact Multiset.mem_toFinset.mpr ((mem_nthRoots (by omega : 0 < p+1)).mpr
      (mem_filter.mp i).2)
  exact (card_le_card h).trans ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))

lemma diagonal_bound (x : K) (h : x ≠ 0) :
    #(univ.filter (fun y : K => N (frobenius K p) (y+y) = x)) ≤ p+1 := by
  by_cases t : (2:K) = 0
  · have i : univ.filter (fun y : K => N (frobenius K p) (y+y) = x) = ∅ := by
      refine eq_empty_of_forall_notMem fun y b => ?_
      have j := (mem_filter.mp b).2
      rw [← two_mul,t,zero_mul,N,zero_mul] at j
      exact h j.symm
    rw [i,card_empty]
    omega
  refine le_trans (card_le_card_of_injOn (fun y => y+y) ?_ ?_) (fiber_le p x)
  · intro y b
    exact mem_filter.mpr ⟨mem_univ _,(power p _).symm.trans (mem_filter.mp b).2⟩
  · intro y _ z _ i
    exact mul_left_cancel₀ t (by simpa only [two_mul] using i)

theorem loop_bound [Fintype I] (w : ∀ i, a i ≠ 0) :
    #(loops (frobenius K p) a) ≤ Fintype.card I * (p+1) := by
  rw [loops,card_filter,Fintype.sum_prod_type,sum_comm]
  refine (sum_le_sum (g := fun _ => p+1) ?_).trans (by simp)
  intro i _
  rw [← card_filter]
  exact diagonal_bound p _ (mul_ne_zero (w i) (w i))

#print axioms power
#print axioms fiber_le
#print axioms diagonal_bound
#print axioms loop_bound
end Bounds714.Norm
