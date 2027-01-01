import ErdosGraph3.PairStarIndependent

/-!
# Projection to an arbitrary finite list

The law of the restriction of a block to any embedded list
is the independent product of those leaf laws. This holds for
every event, including tests of the joint product at a centre.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

def view (e : I ↪ idx m) (x : Block X m) (i : I) := entry m x (e i)

omit [DecidableEq I] [Fintype X] in
lemma indicators (x y : I → X) : ind (x = y) = ∏ i, ind (x i = y i) := by
  by_cases h : x = y
  · subst y
    simp [ind]
  have g : ¬∀ i, x i = y i := fun l => h (funext l)
  obtain ⟨i,k⟩ := not_forall.mp g
  rw [show ind (x = y) = 0 from if_neg h]
  exact (prod_eq_zero (mem_univ i) (show ind (x i = y i) = 0 from if_neg k)).symm

lemma atom (σ : Law X) (x : X) : mean σ (fun y => ind (y = x)) = σ x := by
  simp [mean,ind,mul_ite]

lemma image_atom (S : Laws X m) (e : I ↪ idx m) (x : I → X) :
    mean (draw m S) (fun y => ind (view e y = x)) =
      productLaw (fun i => entry m S (e i)) x := by
  simp_rw [indicators]
  have l := subprobe S e (fun i y => ind (y = x i))
  simp only [atom] at l
  exact l

lemma sum_mean (σ : Law X) (g : X → Y → ℝ) :
    mean σ (fun x => ∑ y, g x y) = ∑ y, mean σ (fun x => g x y) := by
  simp only [mean,Finset.mul_sum]
  rw [sum_comm]

theorem project (S : Laws X m) (e : I ↪ idx m) (P : (I → X) → Prop) :
    pr (draw m S) (fun x => P (view e x)) =
      pr (productLaw (fun i => entry m S (e i))) P := by
  rw [event,event]
  have v : ∀ x, ind (P (view e x)) =
      ∑ y : I → X, ind (view e x = y) * ind (P y) := by
    intro x
    rw [sum_eq_single (view e x)]
    · simp [ind]
    · intro y _ h
      rw [show ind (view e x = y) = 0 from if_neg h.symm,zero_mul]
    · simp
  simp_rw [v]
  rw [sum_mean]
  simp only [right,image_atom]
  rfl

#print axioms image_atom
#print axioms project
end Bounds562.Star
