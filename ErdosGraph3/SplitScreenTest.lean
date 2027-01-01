import ErdosGraph3.SplitScreenResponse

/-!
# Paying for the discarded mass under any changed law

The test on the second kernel is against the proposed leaf
law. The first row can be fixed before applying the test.
Only rows whose discarded mass is small require a conclusion.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

def violation (ν τ : Law Y) (F G : X → Y → ℝ) (η : ℝ) (x z : X) :=
  missing ν τ F G x ≤ 2*η ∧ 4*η < cost ν τ F G x z

def charge (L H η : ℝ) := exp (-H) * exp L / η

theorem Pair.one (p : Pair μ ν F) (q : Pair ρ τ G)
    (u : ∀ x y, G x y ≤ exp L) (h : 0 < η)
    (t : Rectangle τ ξ G (3/2) (exp (-H))) (x : X) :
    pr ξ (violation ν τ F G η x) ≤ charge L H η := by
  have j : ∀ y, 0 ≤ loss ν τ F G x y ∧ loss ν τ F G x y ≤ exp L :=
    fun y => ⟨loss_pos _ _ _ _ _ _,(p.loss_le q x y).trans (u x y)⟩
  refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_)
    (t.test.extra h (exp_pos _).le j)
  rintro z ⟨a,b⟩
  change (3/2)*missing ν τ F G x + η < cost ν τ F G x z
  linarith only [a,b]

theorem Pair.two (p : Pair μ ν F) (q : Pair ρ τ G)
    (u : ∀ x y, G x y ≤ exp L) (h : 0 < η)
    (t : Rectangle τ ξ G (3/2) (exp (-H))) (ζ : Law X) :
    pr (ζ.prod ξ) (fun s => violation ν τ F G η s.1 s.2) ≤ charge L H η :=
  slices (fun x => p.one q u h t x)

theorem Pair.transfer {B : X → X → Y → ℝ} (p : Pair μ ν F) (q : Pair ρ τ G)
    (h : ∀ x z y, 0 ≤ B x z y ∧ B x z y ≤ 1) {x z : X}
    (a : missing ν τ F G x ≤ 2*η) (b : missing ν τ F G z ≤ 2*η)
    (i : ¬violation ν τ F G η x z) (j : ¬violation ν τ F G η z x) :
    response τ G B x z ≤ response ν F B x z + 8*η := by
  have w : cost ν τ F G x z ≤ 4*η := le_of_not_gt (fun l => i ⟨a,l⟩)
  have t : cost ν τ F G z x ≤ 4*η := le_of_not_gt (fun l => j ⟨b,l⟩)
  linarith only [p.response_le q h x z,w,t]

#print axioms Pair.one
#print axioms Pair.two
#print axioms Pair.transfer
end Bounds562.Star.Screen
