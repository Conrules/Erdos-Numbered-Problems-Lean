import ErdosGraph3.StarCopiesQuadratic

/-!
# Transferring rectangular tests across a fresh draw

A map preserving expectations also preserves the kernel test.
This allows one fresh coordinate to be appended without using
dummy slots, keeping the exact number of factors.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ}

lemma empty_kernel (μ : Law V) (σ : Law X) (L H δ : ℝ) :
    Kernel μ σ (fun _ _ => 1) 0 L H δ := by
  constructor
  · simp
  intro f g B h u v
  simp only [val,Nat.cast_zero,zero_mul,exp_zero,one_mul,right,add_zero]
  exact le_rfl

theorem transfer (k : Kernel μ σ F n L H δ) (τ : Law Y) (f : X → Y)
    (w : ∀ g : Y → ℝ, mean σ (fun x => g (f x)) = mean τ g)
    (r : ∀ x, F x = G (f x)) (s : Function.Surjective f) :
    Kernel μ τ G n L H δ := by
  constructor
  · intro y v
    obtain ⟨x,rfl⟩ := s y
    rw [←r]
    exact k.values x v
  intro a g B h u v
  have j := k.test (fun x => a (f x)) g B h (fun x => u _) v
  rw [val,←w,←w a]
  simp only [val,r] at j
  exact j

#print axioms empty_kernel
#print axioms transfer
end Bounds562.Star.Copies
