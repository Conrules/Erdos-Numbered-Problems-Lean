import ErdosGraph3.RamseyOptimalPromote

/-!
# Two small tables for the high-uniformity construction

A direct lookup uses the initial singleton count, the smaller
side size and the grade on the other side. A root pair opposite
a non-caterpillar calls the second table, on that non-caterpillar.
For large parameters the table indices only need parity.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

structure Masks where
  main : ℕ
  second : ℕ
  deriving DecidableEq

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

variable {M : Masks}

def foldAt (a b : ℕ) := if b < a then b else a + b%2

def directBit (M : Masks) (s : Tag) :=
  if 4 ≤ s.l then decide (s.grade = 2 ∧ (s.p+s.q)%2 = 0)
  else
    let g := if s.p < 6 ∧ s.p ≠ s.q then s.b else 0
    M.main.testBit ((s.l*8+foldAt 6 s.p)*3+g)

def secondBit (M : Masks) (s : Tag) :=
  M.second.testBit ((foldAt 4 s.l*8+foldAt 6 s.p)*3+s.grade)

def simple (M : Masks) (z : Bool) (s : Tag) : Bool :=
  if s.cherry then decide (s.b = 0 ∧ z = false)
  else directBit M s == z

def inner (M : Masks) (z : Bool) (s : Tag) := secondBit M s == z

def inspect (F : ℕ → Shape → Shape → Bool) (t : Shape) : Bool :=
  let d := mass t - mass (core t)
  match core t with
  | tip => false
  | join p q => if mass p ≤ mass q then F d p q else F d q p

theorem View.inspect_eq (v : View t d p q) (F : ℕ → Shape → Shape → Bool)
    (e : mass p = mass q → F d p q = F d q p) :
    inspect F t = F d p q := by
  have a := v.low
  have b := v.high
  have c := v.order
  unfold inspect
  rcases v.sides with h|h
  · rw [h.base ⟨_,_,a,b,rfl⟩,h.size,Nat.add_sub_cancel_left]
    exact if_pos c
  rw [h.base ⟨_,_,b,a,rfl⟩,h.size,Nat.add_sub_cancel_left]
  dsimp only
  split
  · exact (e (by omega)).symm
  rfl

def childBit (M : Masks) (t : Shape) :=
  inspect (fun d p q => secondBit M (record d p q)) t

def chooseBit (M : Masks) (d : ℕ) (p q : Shape) :=
  if (record d p q).cherry then
    if grade q = 0 then false else childBit M q
  else directBit M (record d p q)

def colour (M : Masks) := inspect (chooseBit M)

#print axioms View.inspect_eq
end Bounds562.Step.Optimal
