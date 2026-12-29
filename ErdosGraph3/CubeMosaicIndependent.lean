import ErdosGraph3.CubeMosaicAverage

/-!
# The reversal event is independent of the inside word

Assume each of the four parts is nonempty. With the contents
of one block held fixed, its outer sign is reversed for
exactly one fourth of all choices.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Mosaic

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {m : Fin 4 → ℕ} {n : ℕ} {e : Layout n m} {f : Parts m}
  {a c : Fin 4} {x : Finset (Fin n)} {b u v : ℝ}

def select (a : Fin 4) (s : State) (u v : ℝ) := if a = label s then v else u

theorem scalar (a : Fin 4) (s : State) (u v : ℝ) :
    select a s u v = u + (oneBit s a : ℝ)*(v-u) := by
  by_cases e : a = label s <;> simp [select,oneBit,e,eq_comm]

theorem combine (a : Fin 4) (s : State) (u v : ℝ) :
    select a s u v + select a (s+Dense.step (a+1)) u v +
    select a (s+Dense.step (a+2)) u v + select a (s+Dense.step (a+1)+Dense.step (a+2)) u v =
    3*u + v := by
  have t := congrArg (Nat.cast : ℕ → ℝ) (one_of_four s a)
  push_cast at t
  simp only [scalar]
  linear_combination (v-u)*t

theorem independent (h : ∀ a, 0 < m a) (e : Layout n m) (a : Fin 4)
    (F G : Finset (Fin (m a)) → ℝ) :
    4*(uniform _).E (fun x =>
      select a (color e x) (F (word e a x)) (G (word e a x))) =
    3*(uniform _).E F + (uniform _).E G := by
  let i : Fin (m (a+1)) := ⟨0,h _⟩
  let j : Fin (m (a+2)) := ⟨0,h _⟩
  have u : a ≠ a+1 := (show ∀ z : Fin 4, z ≠ z+1 by decide) a
  have v : a ≠ a+2 := (show ∀ z : Fin 4, z ≠ z+2 by decide) a
  rw [← avg_four (e.symm ⟨a+1,i⟩) (e.symm ⟨a+2,j⟩)]
  simp only [color_move,outside e u,outside e v,combine]
  rw [(uniform _).add,(uniform _).left,mean_word e a F,mean_word e a G]

theorem mean_part (h : ∀ a, 0 < m a) (e : Layout n m) (f : Parts m) (a : Fin 4) :
    4*(uniform _).E (fun x => tally (pick (f a) a (label (color e x))) (word e a x)) =
      3*area (f a) + area (other (f a)) := by
  rw [← mean_tally,← mean_tally,← independent h e a]
  congr 1
  refine (uniform _).congr fun x => ?_
  unfold pick select
  split <;> rfl

theorem area_sum (h : ∀ a, 0 < m a) (e : Layout n m) (f : Parts m) :
    4*area (assemble e f) = ∑ a, (3*area (f a) + area (other (f a))) := by
  rw [← mean_tally,funext (tally_sum e f),
    mean_sum univ (fun a x => tally (pick (f a) a (label (color e x))) (word e a x)),mul_sum]
  exact sum_congr rfl fun a _ => mean_part h e f a

end Mosaic

#print axioms Mosaic.combine
#print axioms Mosaic.independent
#print axioms Mosaic.area_sum
end Bounds86
