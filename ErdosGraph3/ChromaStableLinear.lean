import ErdosGraph3.ChromaStableDescent
import ErdosGraph3.ChromaRamseyDensity

/-!
# A density or clique dichotomy at linear order

Let a critical set of chromatic number k+1 have at most
Mk/4 vertices. If every induced subgraph of that set has
average degree at most k+a for a positive integer a, then
the clique deficit is at most a constant depending only
on M times a. In particular the error is bounded when
the surplus is bounded.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

open Separator
variable [Fintype V]

lemma fit (v : 64 ≤ M) (w : 4*n ≤ M*k) (p : 0 < a)
    (f : factor M*a ≤ k) :
    ∃ z, 0 < z ∧ M^3*z+fee M (M^4)*a ≤ k ∧ fee M (M^4)*a ≤ z ∧ n ≤ M^4*z := by
  let z := k/(2*M^3)
  have pm : 0 < M := by omega
  have h : 0 < 2*M^3 := by positivity
  have i := Nat.mul_div_le k (2*M^3)
  have g := Nat.lt_mul_div_succ k h
  change 2*M^3*z ≤ k at i
  change k < 2*M^3*(z+1) at g
  have t : 0 < fee M (M^4)*a := Nat.mul_pos (fee_pos v _) p
  have c : fee M (M^4)*a ≤ z := by
    apply (Nat.le_div_iff_mul_le h).mpr
    unfold factor at f
    linarith only [f,Nat.zero_le k]
  have b : z ≤ M^3*z := Nat.le_mul_of_pos_left _ (by positivity)
  have l : k ≤ 4*M^3*z := by
    have r : z+1 ≤ 2*z := by omega
    linarith only [g,Nat.mul_le_mul_left (2*M^3) r]
  exact ⟨z,by omega,by linarith only [b,c,i],c,
    by linarith only [w,Nat.mul_le_mul_left M l]⟩

theorem linear (u : ¬ Paint G S k) (v : 64 ≤ M) (w : 4*#S ≤ M*k)
    (p : 0 < a) (b : Sparse G S (k+a)) :
    k < G.cliqueNum + factor M*a := by
  by_contra! h
  obtain ⟨z,t,l,c,e⟩ := fit v w p (by omega)
  obtain ⟨T,i,g⟩ := critical_subset u
  have f := (card_le_card i).trans e
  have q : Sparse G T (k+a) := fun _ j => b _ (j.trans i)
  have r := descent g q v t l c f p f
  have j : fee M (M^4)*a ≤ factor M*a := by
    unfold factor
    rw [mul_assoc]
    have : 0 < M := by omega
    exact Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem alternative (u : ¬ Paint G S k) (v : 64 ≤ M) (w : 4*#S ≤ M*k)
    (p : 0 < a) :
    k < G.cliqueNum + factor M*a ∨
    ∃ T ⊆ S, #T*(k+a) < 2*mass G T := by
  by_cases b : Sparse G S (k+a)
  · exact Or.inl (linear u v w p b)
  unfold Sparse at b
  push Not at b
  obtain ⟨T,i,g⟩ := b
  exact Or.inr ⟨T,i,by rw [mass,←induced_sum];exact g⟩

#print axioms fit
#print axioms linear
#print axioms alternative
end Bounds87.Stable
