import ErdosGraph3.SplitCubicIdentical

/-!
# Binomial gains for arbitrary sets of repeated coordinates

For each switched edge inject the same index set into a larger
sample. The injections may have overlapping ranges. Independent
copies give the required interchangeability for all marks of a
fixed size.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {μ : X → ℝ} {ν : Y → ℝ} {τ : Z → ℝ} {W : X → Y → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {H : Type} [Fintype H]

variable {L : Type} [Fintype L] [DecidableEq L] {g₁ g₂ g₃ : I ↪ L} {K : ℝ}
  {β : H → ℝ} {A : H → X → ℝ} {B : H → Y → ℝ} {C : H → Z → ℝ}
  {P : X → Y → ℝ} {Q : Y → Z → ℝ} {R : Z → X → ℝ}
  {U : H → X → Y → ℝ} {V : H → Y → Z → ℝ} {F : H → Z → X → ℝ}

theorem three_iid (J : Finset I)
    (p : Bases (iid β) (side μ A) (side ν B) (side τ C) (S := L → H))
    (ha : (across g₁ P U).Bound (iid β) (side μ A) (side ν B) K)
    (hb : (across g₂ Q V).Bound (iid β) (side ν B) (side τ C) K)
    (hc : (across g₃ R F).Bound (iid β) (side τ C) (side μ A) K) :
    (Fintype.card I).choose J.card * triangles (iid β) (side μ A) (side ν B) (side τ C)
      ((across g₁ P U).mask J) ((across g₂ Q V).mask J) ((across g₃ R F).mask J) ≤ K := by
  rw [← family_size J]
  exact three p ha hb hc (flat g₁ β μ ν A B P U J)
    (flat g₂ β ν τ B C Q V J) (flat g₃ β τ μ C A R F J)

section

variable {L : Type} [Fintype L] [DecidableEq L] {g₁ g₂ : I ↪ L} {K : ℝ}
  {w : S → ℝ} {β : S → H → ℝ} {b : S → Y → ℝ} {c : S → Z → ℝ}
  {U : S → H → Y → ℝ} {V : S → H → Z → ℝ} {G : S → Y → Z → ℝ}

theorem two_iid (J : Finset I) (p : Bases w (fun s => iid (β s)) b c (X := L → H))
    (ha : (arm g₁ U).Bound w (fun s => iid (β s)) b K)
    (hf : (arm g₂ V).Bound w (fun s => iid (β s)) c K)
    (t : cm w b c G ≤ K) :
    (Fintype.card I).choose J.card * triangles w (fun s => iid (β s)) b c
      ((arm g₁ U).mask J) G (fun s => Function.swap ((arm g₂ V).mask J s)) ≤ K := by
  rw [← family_size J]
  exact two p ha hf t (fixed g₁ β b U J) (fixed g₂ β c V J)

end

#print axioms three_iid
#print axioms two_iid
end Bounds562.Cubic
