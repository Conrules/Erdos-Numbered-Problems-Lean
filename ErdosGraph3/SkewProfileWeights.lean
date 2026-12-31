import ErdosGraph3.SkewProfileLimit

/-!
# The odd weights of a tolerance list

Repeating each tolerance equally many times multiplies the
leading density count by the square of the repetition parameter.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

def weighted : List ℝ → ℝ
  | [] => 0
  | p::L => (2*(L.length:ℝ)+1)*p + weighted L

lemma bias_le (a : proper L) : bias L ≤ weighted L := by
  induction L with
  | nil => exact le_rfl
  | cons p L ih =>
    obtain ⟨⟨h,_⟩,b⟩ := proper_cons.mp a
    rw [bias,weighted]
    linarith only [ih b,h]

lemma repeat_head (r : ℕ) (p : ℝ) (L : List ℝ) :
    weighted (List.replicate r p ++ L) =
      ((r:ℝ)^2 + 2*r*L.length)*p + weighted L := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,weighted,ih,List.length_append,List.length_replicate]
    push_cast
    ring

lemma cost_repeat (r : ℕ) (p : ℝ) (L : List ℝ) :
    cost (List.replicate r p ++ L) = r*rate p + cost L := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,cost,ih]
    push_cast
    ring

def stretch (r : ℕ) : List ℝ → List ℝ
  | [] => []
  | p::L => List.replicate r p ++ stretch r L

lemma proper_stretch (r : ℕ) (a : proper L) : proper (stretch r L) := by
  induction L with
  | nil => simp [proper,stretch]
  | cons p L ih =>
    obtain ⟨h,b⟩ := proper_cons.mp a
    intro q i
    rcases List.mem_append.mp i with j|j
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp j
      exact h
    exact ih b q j
#print axioms bias_le
#print axioms repeat_head
#print axioms proper_stretch
end Bounds563.Profile
