import ErdosGraph3.OctetLeast
import ErdosGraph3.OctetConflict

/-!
# Testing a new row against four distinguished rows

A star is the list of the four cuts from a new row. Fix the
colour x on the new row. A bit of extendWord indicates a possible
four-tuple of colours on the distinguished rows in that column.
-/

namespace Bounds811.Octet
open Finset

structure Star where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def choices (s : ℕ) (x : I) :=
  (if side s x then s else s ^^^ 255) ^^^ (2^x.val)

def extendWord (q : Quad) (t : Star) (x : I) :=
  q.word &&& colA (choices t.a x) &&& colB (choices t.b x) &&&
    colC (choices t.c x) &&& colD (choices t.d x)

theorem choice_hit {s : ℕ} {x y : I} (he : side s y = side s x) (hn : y ≠ x) :
    side (choices s x) y = true := by
  have h₀ : (255:ℕ).testBit y.val := by clear he hn; revert y; decide +kernel
  have h₁ := Nat.testBit_two_pow_of_ne (Fin.val_ne_of_ne hn.symm)
  have h₂ : s.testBit y.val = s.testBit x.val := he
  cases h : side s x <;> unfold side at h <;>
    simp [side,choices,h₀,h₁,h₂,h]

variable {V : Type*} [Fintype V] (b : Base V) {i j x y : I}

def Base.star (x : I) : Star :=
  ⟨b.F.wall b.i x,b.F.wall b.j x,b.F.wall b.k x,b.F.wall b.l x⟩

def Base.bit (v : V) :=
  pos (b.F.val b.i v) (b.F.val b.j v) (b.F.val b.k v) (b.F.val b.l v)

theorem Frame.chooses (F : Frame V) (hne : i ≠ j) (v : V) :
    side (choices (F.wall i j) (F.val j v)) (F.val i v) :=
  choice_hit (F.linked _ _ hne v) (F.apart _ _ hne v)

theorem Base.extend_hit (hx : b.Other x) (v : V) :
    (extendWord b.first (b.star x) (b.F.val x v)).testBit (b.bit v) := by
  obtain ⟨a,c,d,e⟩ := hx
  simp only [extendWord,Nat.testBit_and,Bool.and_eq_true]
  unfold bit
  refine ⟨⟨⟨⟨b.F.in_word b.ok v,?_⟩,?_⟩,?_⟩,?_⟩
  · exact liftA (b.F.chooses a v)
  · exact liftB (b.F.chooses c v)
  · exact liftC (b.F.chooses d v)
  · exact liftD (b.F.chooses e v)

def colors : List I := [0,1,2,3,4,5,6,7]

theorem in_colors (x : I) : x ∈ colors := by revert x; decide +kernel

def collect (f : I → ℕ) : ℕ :=
  f 0 ||| (f 1 ||| (f 2 ||| (f 3 ||| (f 4 ||| (f 5 ||| (f 6 ||| f 7))))))

theorem bit_collect {f : I → ℕ} {k : ℕ} (x : I) (h : (f x).testBit k) :
    (collect f).testBit k := by
  simp only [collect,Nat.testBit_or,Bool.or_eq_true]
  fin_cases x
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))

theorem positive_word {w i : ℕ} (h : w.testBit i) : 0 < w := by
  by_contra! hn
  have := Nat.eq_zero_of_le_zero hn
  simp [this] at h

#print axioms choice_hit
#print axioms Base.extend_hit
#print axioms bit_collect
end Bounds811.Octet
