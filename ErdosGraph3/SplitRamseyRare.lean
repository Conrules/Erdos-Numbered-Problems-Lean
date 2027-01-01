import ErdosGraph3.SplitRamseyWeights

/-!
# One step of the clique rarity induction

Rare quantifies over all admissible laws, which need not be equal.
The extension laws are fixed before those choices, but the factors
on the fresh pairs may depend on the latter. Extension has an
unweighted exceptional probability, before conditioning on a clique.
No conclusion about existence of a split is built into the induction.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {V : Type} [Fintype V] {σ μ ν : Law V}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

variable {F : Family V L} {c : Finset V → Bool} {E G A : SimpleGraph V}
  {D B δ : ℝ}

def Rare (F : Family V L) (c : Finset V → Bool) (μ : Law V) (r d : ℝ)
    (i : ℕ) (E : SimpleGraph V) : Prop :=
  ∀ X : Laws V i, Fits r μ i X → ∀ w, Bundle F d i X w →
    avg (draw i X) w (clique c E i) ≤ exp (-d)

def Extend (F : Family V L) (c : Finset V → Bool) (σ μ : Law V)
    (B r b h : ℝ) (i : ℕ) (E G : SimpleGraph V) : Prop :=
  ∃ Y : Laws V i, Fits B σ i Y ∧ ∀ X : Laws V i, Fits r μ i X →
    ∃ K : Block V (i+1) → ℝ, Fresh F b i X Y K ∧
    pr (draw i X) (bad (draw i Y) b K (clique c G i) (clique c E (i+1))) ≤ exp (-h)

lemma Rare.empty (z : ∀ x, ¬clique c E i x) (F : Family V L) (σ : Law V) (r d : ℝ) :
    Rare F c σ r d i E := by
  intro X _ w _
  rw [avg_never _ _ z]
  exact (exp_pos _).le

theorem descend (s : Rare F c σ R D (i+1) E)
    (v : Extend F c σ μ B r b h i E G) (m : Dom B μ σ)
    (l : 0 ≤ L) (y : 0 ≤ r) (j : r+B ≤ R)
    (x : 0 ≤ d) (w : 0 ≤ b) (u : d+b+log 2 ≤ D)
    (o : d+((2:ℝ)^i)^2*L+log 2 ≤ h) :
    Rare F c μ r d i G := by
  intro X z f g
  obtain ⟨Y,k,a⟩ := v
  obtain ⟨K,t,e⟩ := a X z
  have ll : 0 ≤ log 2 := log_nonneg (by norm_num)
  have xy := (z.lift m j).join (k.weaken (show B ≤ R by linarith only [y,j]))
  have f₀ := t.append g (show d ≤ D by linarith only [u,w,ll])
    (show b ≤ D by linarith only [u,x,ll])
  have parent := s _ xy _ f₀
  exact cost (fun a => (g.bounds l a).1) (fun a => (g.bounds l a).2)
    (t.pos l) parent e u o

#print axioms Rare.empty
#print axioms descend
end Bounds562.Split
