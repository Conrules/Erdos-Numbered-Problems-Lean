import ErdosGraph3.PairStarMarked

/-!
# Refreshing independent coordinates

A new independent draw can replace any subset of a product
sample. The one-coordinate formula will allow us to peel
individual vertices from a weighted graph.
-/

noncomputable section
namespace Bounds562.Star.Graph
open Finset Real Split
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  {S : I → Law X} {T : I → I → X → X → ℝ}
  {E : Finset I} {i : I}
  {L H R δ ε b a c d e A B : ℝ} {n : ℕ}

def refresh (E : Finset I) (x y : I → X) (i : I) : X := if i ∈ E then y i else x i

lemma prod_probe (S : I → Law X) (f : I → X → ℝ) :
    mean (productLaw S) (fun x => ∏ i, f i (x i)) = ∏ i, mean (S i) (f i) := by
  simp only [mean,productLaw,←prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ => X) (fun i y => S i y * f i y)).symm

lemma marginal (S : I → Law X) (i : I) (f : X → ℝ) :
    mean (productLaw S) (fun x => f (x i)) = mean (S i) f := by
  let g := fun j : I => if j = i then f else fun _ => (1:ℝ)
  have p : ∀ x : I → X, (∏ j, g j (x j)) = f (x i) := by
    intro x
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ h; simp [g,h]
    simp
  simp_rw [←p]
  rw [prod_probe,prod_eq_single i]
  · simp [g]
  · intro j _ h; simp [g,h,mean_const]
  simp

lemma refreshed_atom (S : I → Law X) (E : Finset I) (z : I → X) :
    mean (productLaw S) (fun x =>
      mean (productLaw S) (fun y => ind (refresh E x y = z))) = productLaw S z := by
  let g := fun i u v => ind ((if i ∈ E then v else u) = z i)
  have e : ∀ i, mean (S i) (fun u => mean (S i) (g i u)) = S i (z i) := by
    intro i
    by_cases h : i ∈ E <;> simp only [g,h,↓reduceIte,mean_const,atom]
  simp_rw [indicators]
  change mean (productLaw S) (fun x => mean (productLaw S) (fun y =>
    ∏ i, g i (x i) (y i))) = _
  have w := fun x : I → X => prod_probe S (fun i => g i (x i))
  simp_rw [w]
  rw [prod_probe S (fun i u => mean (S i) (g i u))]
  simp only [e]
  rfl

theorem resample (S : I → Law X) (E : Finset I) (f : (I → X) → ℝ) :
    mean (productLaw S) (fun x =>
      mean (productLaw S) (fun y => f (refresh E x y))) = mean (productLaw S) f := by
  have p : ∀ x y, f (refresh E x y) =
      ∑ z : I → X, ind (refresh E x y = z) * f z := by
    intro x y
    rw [sum_eq_single (refresh E x y)]
    · simp [ind]
    · intro z _ h
      rw [show ind (refresh E x y = z) = 0 from if_neg h.symm,zero_mul]
    simp
  simp_rw [p]
  simp only [sum_mean,right,refreshed_atom]
  rfl

theorem single (S : I → Law X) (i : I) (f : (I → X) → ℝ) :
    mean (productLaw S) f = mean (productLaw S)
      (fun x => mean (S i) (fun u => f (Function.update x i u))) := by
  conv => lhs; rw [←resample S {i}]
  apply mean_eq
  intro x
  rw [←marginal S i (fun u => f (Function.update x i u))]
  apply mean_eq
  intro y
  apply congrArg f
  funext j
  by_cases h : j = i <;> simp [refresh,Function.update,h]

#print axioms prod_probe
#print axioms resample
#print axioms single
end Bounds562.Star.Graph
