import ErdosGraph3.StarCopiesTransfer

/-!
# Exact deletion estimates for arbitrary subsets

For a selected subset of k leaves prove multiplier exp(kδ)
and error k exp(kL-H) against any rectangular test on the
centre and the entire tuple. The subset may be empty.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Finset I}
  {S : I → Law X} {F : I → X → V → ℝ}

def fresh (i : I) (s : (I → X) × X) := Function.update s.1 i s.2

omit [Fintype I] [Fintype X] in
lemma fresh_onto (i : I) : Function.Surjective (fresh (X := X) i) := by
  intro x
  exact ⟨(x,x i), Function.update_eq_self i x⟩

lemma fresh_mean (S : I → Law X) (i : I) (g : (I → X) → ℝ) :
    mean ((productLaw S).prod (S i)) (fun s => g (fresh i s)) = mean (productLaw S) g := by
  rw [split]
  exact (Graph.single S i g).symm

omit [Fintype I] [Fintype X] [Fintype V] in
lemma fresh_join (F : I → X → V → ℝ) (i : I) (h : i ∉ E) (s : (I → X) × X) :
    join (block F E) (F i) s = block F (insert i E) (fresh i s) := by
  funext w
  rw [join,block,block,prod_insert h,fresh,Function.update_self,mul_comm]
  congr 1
  apply prod_congr rfl
  intro j u
  rw [Function.update_of_ne (show j ≠ i from fun l => h (l ▸ u))]

theorem exact_kernel (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ)
    (l : 0 ≤ L) (d : δ ≤ L)
    (u : ∀ i x v, 0 ≤ F i x v ∧ F i x v ≤ exp L)
    (v : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H))) (E : Finset I) :
    Kernel μ (productLaw S) (block F E) E.card L H δ := by
  induction E using Finset.induction_on with
  | empty =>
    have e : block F ∅ = fun _ _ => 1 := by funext x w; simp [block]
    rw [card_empty,e]
    exact empty_kernel _ _ _ _ _
  | @insert i E h ih =>
    rw [card_insert_of_notMem h]
    exact transfer (ih.combine (Kernel.one l (v i) (u i)) d) _
      (fresh i) (fresh_mean S i) (fresh_join F i h) (fresh_onto i)

#print axioms fresh_join
#print axioms exact_kernel
end Bounds562.Star.Copies
