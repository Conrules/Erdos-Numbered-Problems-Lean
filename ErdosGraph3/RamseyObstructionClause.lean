import ErdosGraph3.RamseyObstructionMinor

/-!
# Small obstructions as finite lists of minors

For a listed host we check its size, gap, and containment of
all its non-caterpillar minors of size r+1 in a given list.
A valid certificate must force a different colour somewhere
on this list.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

def cuts : Shape → List Shape
  | tip => [tip]
  | join p q =>
      cuts p ++ cuts q ++ (cuts p).flatMap fun u => (cuts q).map (join u)

lemma complete (v : Minor u t) : u ∈ cuts t := by
  induction t generalizing u with
  | tip =>
    have e := v.le
    rw [mass] at e
    have w := single.mp (show mass u = 1 by have := positive u; omega)
    simp [cuts,w]
  | join p q l r =>
    rw [cuts,List.mem_append,List.mem_append]
    rcases divide v rfl with a|b|⟨x,y,i,j,rfl⟩
    · exact .inl (.inl (l a))
    · exact .inl (.inr (r b))
    exact .inr (List.mem_flatMap.mpr ⟨x,l i,List.mem_map.mpr ⟨y,r j,rfl⟩⟩)

def Holds (r m d : ℕ) (t : Shape) (A : List Shape) :=
  decide (mass t = m ∧ d ≤ gap t) &&
    (cuts t).all fun x => decide (mass x = r+1 → 0 < gap x → x ∈ A)

def Hit (f : Shape → Bool) (b : Bool) : List Shape → Prop
  | [] => False
  | x :: A => f x ≠ b ∨ Hit f b A

lemma Hit.eq {A : List Shape} (h : ¬Hit f b A) (a : u ∈ A) : f u = b := by
  induction A with
  | nil => contradiction
  | cons x A ih =>
    rw [Hit,not_or,not_not] at h
    rcases List.mem_cons.mp a with rfl|e
    · exact h.1
    exact ih h.2 e

lemma clause (g : Cert (by_shape f) r m d b) (t : Shape) (A : List Shape)
    (h : Holds r m d t A) : Hit f b A := by
  simp only [Holds,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  by_contra w
  apply g t h.1.1 h.1.2
  intro u v e y i
  unfold by_shape at i
  split at i
  · contradiction
  rename_i a
  obtain rfl := Option.some.inj i
  exact Hit.eq w (h.2 u (complete v) e (Nat.pos_of_ne_zero a))

#print axioms complete
#print axioms clause
end Bounds562.Step.Barrier
