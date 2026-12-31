import ErdosGraph3.ShadowGoodmanStability
import ErdosGraph3.ShadowTransfer
import ErdosGraph3.RainbowCutHalf

/-!
# A finite (7,4) bound in terms of the cut error

For linear systems we retain the degree and link deficit
terms. For arbitrary simple systems use the bound on a
linear subsystem and pay at most n/2 triples.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

open Goodman Filter Bounds810.Cuts

variable {n t k : ℕ} {H : Finset (Finset (Fin n))}
  {η ε θ r δ : ℝ}

lemma total_count (h : BES H) (m : Linear H) :
    total (graph H) = 6*(#H:ℝ) := by
  rw [total_eq,weight,ordered_count h m]
  push_cast
  rfl

lemma size_fin (n : ℕ) : Goodman.size (Fin n) = (n:ℝ) := by
  rw [Goodman.size,Fintype.card_fin]

lemma penalty_nn (p : 0 ≤ η) : 0 ≤ penalty t η := by
  unfold penalty
  positivity

theorem stability (h : BES H) (m : Linear H) (pn : 0 < n)
    (a : Cut (graph H) (η * (n:ℝ)^2)) (p : 0 ≤ η) (q : 0 < t) :
    ((n:ℝ)+2)*(18*#H - n*((n:ℝ)+2)) + spread (graph H) + 3*deficit (graph H) ≤
      3*penalty t η*(n:ℝ)^3 := by
  let : Nonempty (Fin n) := ⟨⟨0,pn⟩⟩
  rw [← size_fin] at a
  have u := quantitative a p q
  have v := balance (graph H)
  rw [size_fin,total_count h m] at v
  rw [size_fin] at u
  linarith only [u,v]

theorem linear_density (h : BES H) (m : Linear H) (pn : 0 < n)
    (a : Cut (graph H) (η * (n:ℝ)^2)) (p : 0 ≤ η) (q : 0 < t) :
    18*(#H:ℝ) ≤ (1+3*penalty t η)*(n:ℝ)^2 + 2*n := by
  let : Nonempty (Fin n) := ⟨⟨0,pn⟩⟩
  rw [← size_fin] at a
  have b := bound_of (quantitative a p q) (deficit_nn h m) (penalty_nn p)
  rw [size_fin,total_count h m] at b
  linarith only [b]

theorem density (h : BES H) (pn : 0 < n)
    (a : ∀ F ⊆ H, Linear F → Cut (graph F) (η * (n:ℝ)^2)) (p : 0 ≤ η) (q : 0 < t) :
    18*(#H:ℝ) ≤ (1+3*penalty t η)*(n:ℝ)^2 + 11*n := by
  obtain ⟨F,b,m,c⟩ := linearize h
  rw [Fintype.card_fin] at c
  have u : 2*(#H:ℝ) ≤ 2*#F + n := by exact_mod_cast c
  linarith only [linear_density (h.mono b) m pn (a F b m) p q,u]

#print axioms stability
#print axioms linear_density
#print axioms density
end Bounds1178
