import ErdosGraph3.SplitScreenWeight

/-!
# Passing a weighted witness to the receiver

If a weight of the permitted cap detects too many tuples with
small responses, then more than half of the tested threshold
survives with response changed by at most an additive 8η.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

variable {k : ℕ} {T : Laws X k} {B : X → X → Y → ℝ} {S : X → Prop}

variable {d D A t : ℝ} {C : Family X M} {W : Block X k → ℝ}

def low (ν : Law Y) (F : X → Y → ℝ) (B : X → X → Y → ℝ)
    (a : ℝ) (k : ℕ) (x : Block X k) : Prop :=
  ∀ i j, i ≠ j → response ν F B (entry k x i) (entry k x j) ≤ a

def SharpRows (τ : Law Y) (G : X → Y → ℝ) (H : ℝ) (k : ℕ) (T : Laws X k) :=
  ∀ i, Rectangle τ (entry k T i) G (3/2) (exp (-H))

def OnScreen (T : Laws X k) (S : X → Prop) := ∀ i, passes (entry k T i) S

theorem new_low (p : Pair μ ν F) (q : Pair ρ τ G)
    (b₀ : ∀ x z y, 0 ≤ B x z y ∧ B x z y ≤ 1)
    (w : OnScreen T (screen μ ρ ν τ F G S η))
    {x : Block X k} (h : 0 < draw k T x) (j : ¬spoilt ν τ F G η k x)
    (y : low ν F B a k x) : low τ G B (a+8*η) k x := by
  have f : ∀ i, missing ν τ F G (entry k x i) ≤ 2*η :=
    fun i => (w i _ (point_pos T x h i)).2.2
  intro i t z
  apply (p.transfer q b₀ (f i) (f t) (fun l => j ⟨i,t,z,l⟩)
    (fun l => j ⟨t,i,z.symm,l⟩)).trans
  exact add_le_add (y i t z) le_rfl

theorem transport (p : Pair μ ν F) (q : Pair ρ τ G)
    (u : ∀ x y, G x y ≤ exp L) (h : 0 < η) (t : SharpRows τ G H k T)
    (b₀ : ∀ x z y, 0 ≤ B x z y ∧ B x z y ≤ 1)
    (w : OnScreen T (screen μ ρ ν τ F G S η))
    (l : price k L M d η ≤ H) (m : 0 ≤ M) (g : Bundle C d k T W)
    (P : Block X k → Prop) (v : exp (-d) < avg (draw k T) W P)
    (y : ∀ x, P x → low ν F B a k x) :
    ∃ A : Block X k → Prop, exp (-d)/2 < avg (draw k T) W A ∧
      ∀ x, A x → P x ∧ low τ G B (a+8*η) k x := by
  have j := p.block q u h t
  have e := (mul_le_mul_of_nonneg_left j (exp_pos _).le).trans (fee h l)
  refine ⟨_,retained _ P _ (fun x => (g.bounds m x).2) v e,?_⟩
  rintro x ⟨c,r,o⟩
  exact ⟨c,new_low p q b₀ w r o (y x c)⟩

#print axioms new_low
#print axioms transport
end Bounds562.Star.Screen
