import ErdosGraph3.TriangleSeed
import ErdosGraph3.TriangleColor

/-!
# Seven-colour lower bounds for Erdős 1011

These are the bounds of OpenAI Codex and Cinna Davis
https://itsdavis.com/solved-conjectures/results/erdos-1011/
https://github.com/1337isnot1337/solved-conjectures/blob/72c892f97425dbcf7a530ef2821029882df6e763/results/erdos-1011/SMALL-LIFT.md

The input graph differs in one of the twenty neighbourhoods.
All vertex, edge and colour assertions are verified here. We use
the forcing convention, one larger than the extremal edge count.
-/

namespace Bounds1011

theorem seed43 : Seed 5 43 223 20 9 :=
  ⟨Base.V, inferInstance, Base.G, inferInstance, Base.X, Base.Y, inferInstance,
    inferInstance, Base.free, Base.six, Base.left, Base.right, Base.disj,
    Fintype.card_fin _, Base.pairs, Base.nx, Base.ny⟩

theorem seed87 : Seed 6 87 712 43 21 := seed43.lift

variable {n m : ℕ}

/-- The unbalanced construction starts at n = 87. -/
theorem seven_linear (hn : 87 ≤ n) (hm : m ∈ thresholds 7 n) :
    713 + 43*(n-87) ≤ m := by
  have h := seed87.linear hn hm
  omega

/-- The balanced construction gives f₇(n) ≥ floor((n−23)²/4) − 190. -/
theorem seven_balanced (hn : 108 ≤ n) (hm : m ∈ thresholds 7 n) :
    (n-23)^2/4 ≤ m + 190 := by
  have h := seed87.balanced (s := 23) rfl (by omega) (by omega) hm
  omega

/-- A necessary bound on any eventual additive correction to the edge maximum. -/
theorem seven_correction {C : ℤ} {N : ℕ}
    (h : ∀ n, N ≤ n → ∃ m ∈ thresholds 7 n, (m : ℤ) = (((n-23)^2/4 : ℕ) : ℤ) + C + 1) :
    -191 ≤ C := by
  obtain ⟨m,hm,he⟩ := h (max 108 N) (le_max_right _ _)
  have := seven_balanced (le_max_left _ _) hm
  omega

#print axioms seven_linear
#print axioms seven_balanced
#print axioms seven_correction
end Bounds1011
