import ErdosGraph3.BicliqueLowerLog

/-!
# Lower bounds in Erdős problem 560

The local bound holds for every forcing graph. It doubles
for hosts without four-cliques, including bipartite hosts.
-/

noncomputable section
namespace Bounds560.Lower
open Finset SimpleGraph Filter Real Bounds560.Local
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {x y : V}
  {k m n : ℕ} {a b c r t u z : ℝ}

/-- Every forcing graph has an edge on many distinct four-cycles. -/
theorem cycles [Fintype V] (h : arrows G n n) (p : 2 ≤ n) :
    ∃ x y, G.Adj x y ∧ 2 * main n < (#(corners G x y):ℝ) := by
  obtain ⟨x,y,j,l⟩ := four_cycles h p
  exact ⟨x,y,j,invert p (by positivity) l⟩

theorem tradeoff [Fintype V] (h : arrows G n n) (p : 2 ≤ n) :
    ∃ x y, G.Adj x y ∧ 2*main n + G.degree x + G.degree y <
      (G.edgeSet.ncard:ℝ) + 1 + #(fours G x y) := by
  obtain ⟨x,y,j,l⟩ := cycles h p
  refine ⟨x,y,j,?_⟩
  have u : (#(corners G x y):ℝ) + G.degree x + G.degree y ≤
      (G.edgeSet.ncard:ℝ) + 1 + #(fours G x y) := by exact_mod_cast penalty j
  linarith only [l,u]

theorem without_four [Fintype V] (h : arrows G n n) (f : G.CliqueFree 4) (p : 2 ≤ n) :
    2 * main n < (G.edgeSet.ncard:ℝ) :=
  invert p (by positivity) (sparse f h p)

theorem on_host [Fintype V] (h : arrows G n n) (p : 2 ≤ n) :
    main n < (G.edgeSet.ncard:ℝ) := by
  linarith only [invert p (by positivity) (general h p)]

theorem lower (p : 2 ≤ n) :
    (2:ℝ)^n / exp 1^2 * ((n:ℝ)-1) * ((n:ℝ)-1-log n) < (size n:ℝ) := by
  have h := invert p (by positivity) (discrete p)
  unfold main at h
  linarith only [h]
#print axioms cycles
#print axioms tradeoff
#print axioms without_four
#print axioms on_host
#print axioms lower
end Bounds560.Lower
