import ErdosGraph3.StarCopiesSharp

/-!
# Whole-list masks suffice for graph extensions

Apply the quadratic form of the copy estimate at each extra
vertex. The root probability here uses independent samples.
The input need not give pair tests against masks of the centre.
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

variable {T : I → I → X → X → ℝ} {r : I → ℕ} {ε : ℝ}

theorem by_lists (g : Fintype.card I = n) (h : 0 < n)
    (v : 0 < b) (w : b ≤ 1) (l : 0 ≤ L) (t : 0 < ε) (s : ε ≤ 1)
    (j : 48*(n:ℝ)^3*b ≤ ε) (o : Graph.Ordered T E r)
    (u : ∀ i ∈ E, Suite (S i) S (T i) n L b H)
    (p : ∀ i ∈ E, ∀ k x, 1-b ≤ z (S i) (T i k) x)
    (y : price (tune n) n L b (Graph.depth n L ε R) ≤ H) :
    pr (productLaw S) (fun x => ε < |Graph.density S T E x - 1|) ≤ exp (-R) := by
  have m : Graph.Local S T E L (12*(n:ℝ)^2*b) (Graph.depth n L ε R) := by
    refine ⟨fun i d => (u i d).cap,?_⟩
    intro i d
    refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_)
      ((u i d).quadratic_bound v w h y)
    exact fun x z => .inr ⟨fun k => p i d k (x k),z⟩
  apply Graph.Inspected.tails t
  intro P
  refine Graph.root_test l h g t s (by positivity) (by linarith only [j]) o m ?_
    (fun _ => ⟨ind_pos _,ind_le _⟩)
  intro x y d
  exact congrArg (fun z => ind (P z)) (Graph.density_roots S T E x y d)

theorem by_pairs (g : Fintype.card I = n) (h : 0 < n)
    (v : 0 < b) (w : b ≤ 1) (d : 0 ≤ δ) (l : δ ≤ L) (e : 4*(n+1)*δ ≤ b)
    (t : 0 < ε) (s : ε ≤ 1) (j : 48*(n:ℝ)^3*b ≤ ε) (o : Graph.Ordered T E r)
    (u : ∀ i ∈ E, ∀ k x z, 0 ≤ T i k x z ∧ T i k x z ≤ exp L)
    (a : ∀ i ∈ E, ∀ k, Rectangle (S i) (S k) (T i k) (1+δ) (exp (-H)))
    (p : ∀ i ∈ E, ∀ k x, 1-b ≤ z (S i) (T i k) x)
    (y : price (tune n) n L b (Graph.depth n L ε R) + overhead n L ≤ H) :
    pr (productLaw S) (fun x => ε < |Graph.density S T E x - 1|) ≤ exp (-R) :=
  by_lists g h v w (d.trans l) t s j o
    (fun i f => of_rectangles (S i) S (T i) g v w d l e (u i f) (a i f) y) p le_rfl

#print axioms by_lists
#print axioms by_pairs
end Bounds562.Star.Copies
