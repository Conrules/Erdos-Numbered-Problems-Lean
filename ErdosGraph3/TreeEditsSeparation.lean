import ErdosGraph3.TreeEditsDistance
import ErdosGraph3.TreeEditsMany
import ErdosGraph3.TreePriceSeparation

/-!
# Quantitative separation from unrestricted colourings

On the cube of height floor(k²/6), both types of colouring exist.
The distance is a count of unordered triples. For every positive
loss ε, it is eventually at least N^(3-ε), and the tree colourings
also have that many triple-disjoint monochromatic (k+1)-sets.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

def Gap (n k : ℕ) (ε : ℝ) :=
  (∃ d : Finset (Cube.Word n) → Bool, ¬Has d univ k) ∧
    ∀ c : Finset (Cube.Word n) → Bool, Cube.LocalRule c →
      (∀ d, ¬Has d univ k → ((2:ℝ)^n)^(3-ε) ≤ #(changes univ c d)) ∧
      ∃ G, Pack c univ (k+1) 3 G ∧ ((2:ℝ)^n)^(3-ε) ≤ #G

theorem separation (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Gap ⌊(k:ℝ)^2/6⌋₊ k ε := by
  have a : (0:ℝ) < 1/7 := by norm_num
  filter_upwards [separate,distance a u,triple_disjoint a
    (log_pos (by norm_num : (1:ℝ) < 2)) u,eventually_ge_atTop (7:ℕ)] with k g h w j
  have v : (7:ℝ) ≤ k := by exact_mod_cast j
  have l : 1/7*(k:ℝ)^2 ≤ (⌊(k:ℝ)^2/6⌋₊:ℝ) := by
    linarith only [Nat.lt_floor_add_one ((k:ℝ)^2/6),pow_le_pow_left₀ (by norm_num) v 2]
  refine ⟨g.1,?_⟩
  intro c f
  refine ⟨fun d => h _ l c d f,?_⟩
  obtain ⟨G,p,q⟩ := w _ l f.tree Subset.rfl (card_depth f.tree)
  rw [f.tree.size] at q
  push_cast at q
  exact ⟨G,p,q⟩

#print axioms separation
end Bounds564.Edits
