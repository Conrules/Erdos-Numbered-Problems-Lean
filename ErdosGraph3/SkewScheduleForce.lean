import ErdosGraph3.SkewSchedulePrepend

/-!
# A finite variable-tolerance lower bound for F

Run one schedule in each colour, tracking both remaining
costs until the first schedule finishes.
-/

noncomputable section
namespace Bounds563.Plan
open Finset SimpleGraph Real Filter Bounds563 Bounds563.Select
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℕ}

/-- The two lists may be chosen independently. Only the list of
the colour used at a step advances. -/
theorem either (G : SimpleGraph V) (a : 0 < t) (l : valid t L) (r : valid t R)
    (n : 4*(t:ℝ)^2 * need t L * need t R ≤ #S) :
    success G S t L ∨ success Gᶜ S t R := by
  induction L generalizing S R with
  | nil => exact Or.inl (empty _ _ _)
  | cons w L ih =>
    induction R generalizing S with
    | nil => exact Or.inr (empty _ _ _)
    | cons u R jh =>
      obtain ⟨p,q⟩ := valid_cons.mp l
      obtain ⟨b,c⟩ := valid_cons.mp r
      rcases majority G S with h|h
      · have m : 4*(t:ℝ)^2 * need t L * need t (u::R) * price t w ≤ #S := by
          rw [show need t (w::L) = price t w * need t L by rfl] at n
          linarith only [n]
        obtain ⟨X,x,j,Y,y,d,f,e⟩ := Select.select h p a (need_both q r) m
        rcases ih q r f with u|u
        · exact Or.inl (prepend x j y d e u)
        exact Or.inr (u.restrict y)
      have m : 4*(t:ℝ)^2 * need t (w::L) * need t R * price t u ≤ #S := by
        rw [show need t (u::R) = price t u * need t R by rfl] at n
        linarith only [n]
      obtain ⟨X,x,j,Y,y,d,f,e⟩ := Select.select h b a (need_both l c) m
      rcases jh c f with v|v
      · exact Or.inl (v.restrict y)
      exact Or.inr (prepend x j y d e v)

theorem force (a : 0 < t) (l : valid t L)
    (e : error t L ≤ α * (order t L:ℝ) * (order t L - 1))
    (s : 4*(t:ℝ)^2 * (need t L)^2 ≤ n) :
    order t L < F n α := by
  apply bound_of_forcing
  intro G
  have j : 4*(t:ℝ)^2 * need t L * need t L ≤ (#(univ : Finset (Fin n)):ℝ) := by
    rw [card_univ,Fintype.card_fin,mul_assoc,←sq]
    exact s
  rcases either G a l l j with ⟨X,_,p,q⟩|⟨X,_,p,q⟩
  · exact ⟨X,p,Or.inl (by rw [p];exact q.trans e)⟩
  exact ⟨X,p,Or.inr (by rw [p];exact q.trans e)⟩
#print axioms either
#print axioms force
end Bounds563.Plan
