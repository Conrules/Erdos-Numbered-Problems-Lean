import ErdosGraph3.GraphStarWeight

/-!
# Peeling the highest extra position

Assign a rank to each position. An extra position may interact
with roots and lower-ranked extras. This includes all simple
graph products by orienting each pair once.
-/

noncomputable section
namespace Bounds562.Star.Graph
open Finset Real Split
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  {S : I → Law X} {T : I → I → X → X → ℝ}
  {E : Finset I} {i : I}
  {L H R δ ε b a c d e A B : ℝ} {n : ℕ}

variable {M : (I → X) → ℝ}

variable {r : I → ℕ}

def Ordered (T : I → I → X → X → ℝ) (E : Finset I) (r : I → ℕ) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, r i ≤ r j → ∀ u v, T i j u v = 1

omit [Fintype I] [Fintype X] [DecidableEq I] in
lemma Ordered.mono {D : Finset I} (a : Ordered T E r) (h : D ⊆ E) : Ordered T D r :=
  fun j u k v => a j (h u) k (h v)

omit [Fintype X] in
lemma untouched {j : I} (u : ∀ x v, T j i x v = 1) (x : I → X) (w v : X) :
    kernel (T j) (Function.update x i w) v = kernel (T j) x v := by
  apply prod_congr rfl
  intro t _
  by_cases h : t = i
  · subst t; rw [u,u]
  rw [Function.update_of_ne h]

omit [Fintype X] in
lemma peel_weight (h : i ∉ E) (p : ∀ j ∈ E, r j ≤ r i)
    (a : Ordered T (insert i E) r) (x : I → X) (w : X) :
    weight T (insert i E) (Function.update x i w) = kernel (T i) x w * weight T E x := by
  have f : i ∈ insert i E := mem_insert_self _ _
  unfold weight
  rw [prod_insert h,Function.update_self,untouched (a i f i f le_rfl)]
  congr 1
  apply prod_congr rfl
  intro j l
  have q : j ≠ i := fun t => h (t ▸ l)
  rw [Function.update_of_ne q,untouched (a j (mem_insert_of_mem l) i f (p j l))]

theorem peel (S : I → Law X) (h : i ∉ E) (p : ∀ j ∈ E, r j ≤ r i)
    (a : Ordered T (insert i E) r) (u : Roots (insert i E) M) :
    integral S T (insert i E) M = mean (productLaw S)
      (fun x => M x * weight T E x * z (S i) (kernel (T i)) x) := by
  rw [integral,single S i]
  apply mean_eq
  intro x
  simp only [u.same (mem_insert_self i E),peel_weight h p a,left,right,z]
  ring

#print axioms peel_weight
#print axioms peel
end Bounds562.Star.Graph
