import ErdosGraph3.SplitScreenPairs

/-!
# Unweighted exception for the input tuple of a split

Project the dyadic draw to the product of its leaf laws.
One exceptional event deals with all ordered distinct positions,
regardless of any subsequent weight or clique restriction.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

variable {k : ℕ} {T : Laws X k} {B : X → X → Y → ℝ} {S : X → Prop}

def spoilt (ν τ : Law Y) (F G : X → Y → ℝ) (η : ℝ) (k : ℕ) (x : Block X k) :=
  some_bad (idx k) (violation ν τ F G η) (entry k x)

lemma project_block (T : Laws X k) (P : (idx k → X) → Prop) :
    pr (draw k T) (fun x => P (entry k x)) = pr (productLaw (Split.entry k T)) P :=
  project T (Function.Embedding.refl (idx k)) P

theorem Pair.block (p : Pair μ ν F) (q : Pair ρ τ G)
    (u : ∀ x y, G x y ≤ exp L) (h : 0 < η)
    (t : ∀ i, Rectangle τ (Split.entry k T i) G (3/2) (exp (-H))) :
    pr (draw k T) (spoilt ν τ F G η k) ≤ ((2:ℝ)^k)^2 * charge L H η := by
  have j := all_pairs (P := violation ν τ F G η) (Split.entry k T)
    (show 0 ≤ charge L H η by unfold charge; positivity)
    (fun _ i _ => p.two q u h (t i) _)
  rw [←project_block,idx_size] at j
  push_cast at j
  exact j

def passes (ξ : Law X) (S : X → Prop) := ∀ x, 0 < ξ x → S x

lemma point_pos (T : Laws X k) (x : Block X k) (u : 0 < draw k T x)
    (i : idx k) : 0 < Split.entry k T i (entry k x i) := by
  induction k with
  | zero => exact u
  | succ k ih =>
    have r : 0 < draw k (Prod.fst T) (Prod.fst x) * draw k (Prod.snd T) (Prod.snd x) := u
    change idx k ⊕ idx k at i
    cases i with
    | inl i => exact ih _ _ (pos_of_mul_pos_left r (Law.pos _ _)) i
    | inr i => exact ih _ _ (pos_of_mul_pos_right r (Law.pos _ _)) i

#print axioms project_block
#print axioms Pair.block
#print axioms point_pos
end Bounds562.Star.Screen
