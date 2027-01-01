import ErdosGraph3.GraphStarResample

/-!
# Oriented products for a rooted graph

The kernel T i j takes the state at j, then the state at i.
Each extra position i contributes one star, with unit factors
for absent pairs. Root-only weights are omitted. A mask of
the root coordinates stays fixed under any refresh of the extras.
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

def weight (T : I → I → X → X → ℝ) (E : Finset I) (x : I → X) : ℝ :=
  ∏ i ∈ E, kernel (T i) x (x i)

def density (S : I → Law X) (T : I → I → X → X → ℝ) (E : Finset I) (x : I → X) :=
  mean (productLaw S) (fun y => weight T E (refresh E x y))

def integral (S : I → Law X) (T : I → I → X → X → ℝ) (E : Finset I)
    (M : (I → X) → ℝ) := mean (productLaw S) (fun x => M x * weight T E x)

def Roots (E : Finset I) (M : (I → X) → ℝ) : Prop :=
  ∀ x y, (∀ i, i ∉ E → x i = y i) → M x = M y

omit [Fintype I] [Fintype X] [DecidableEq I] in
lemma Roots.mono {D : Finset I} (u : Roots E M) (j : D ⊆ E) : Roots D M :=
  fun x y h => u x y fun i l => h i fun t => l (j t)

omit [Fintype I] [Fintype X] in
lemma Roots.stable (u : Roots E M) (x y : I → X) : M (refresh E x y) = M x :=
  u _ _ fun _ l => if_neg l

omit [Fintype I] [Fintype X] in
lemma Roots.same (u : Roots E M) (h : i ∈ E) (x : I → X) (v : X) :
    M (Function.update x i v) = M x :=
  u _ _ fun j l => Function.update_of_ne (show j ≠ i from fun p => l (p.symm ▸ h)) _ _

lemma density_roots (S : I → Law X) (T : I → I → X → X → ℝ) (E : Finset I) :
    Roots E (density S T E) := by
  intro x y h
  apply mean_eq
  intro z
  apply congrArg (weight T E)
  funext j
  by_cases u : j ∈ E
  · simp [refresh,u]
  simp [refresh,u,h j u]

lemma tested (S : I → Law X) (T : I → I → X → X → ℝ) (u : Roots E M) :
    integral S T E M = mean (productLaw S) (fun x => M x * density S T E x) := by
  rw [integral,←resample S E]
  simp only [u.stable,left,density]

omit [Fintype X] [DecidableEq I] in
lemma kernel_max (g : Fintype.card I = n) (l : 0 ≤ L)
    (q : ∀ j x w, 0 ≤ T i j x w ∧ T i j x w ≤ exp L) (x : I → X) (w : X) :
    0 ≤ kernel (T i) x w ∧ kernel (T i) x w ≤ exp (n*L) :=
  kernel_values g.le l q x w

omit [Fintype X] [DecidableEq I] in
lemma weight_max (g : Fintype.card I = n) (l : 0 ≤ L)
    (q : ∀ i ∈ E, ∀ j x w, 0 ≤ T i j x w ∧ T i j x w ≤ exp L) (x : I → X) :
    0 ≤ weight T E x ∧ weight T E x ≤ exp (n*(n*L)) := by
  have h := fun i (t : i ∈ E) => kernel_values g.le l (q i t) x (x i)
  refine ⟨prod_nonneg fun i t => (h i t).1,?_⟩
  refine le_trans (b := ∏ _i ∈ E, exp (n*L)) (prod_le_prod
    (fun i t => (h i t).1) (fun i t => (h i t).2)) ?_
  rw [prod_const,←exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_univ E).trans g.le)) (by positivity))

#print axioms density_roots
#print axioms tested
#print axioms weight_max
end Bounds562.Star.Graph
