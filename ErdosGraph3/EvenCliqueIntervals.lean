import ErdosGraph3.EvenCliquePartial
import ErdosGraph3.EvenParabolaResults
import ErdosGraph3.EvenTwistResults

/-!
# Order intervals for three forbidden cycles

Use the two projective direction sets and complete each
fibre of copies. Retain any m lines from the other side.
The additive terms count all edges inside the new cliques.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

theorem six (h : IsPrimePow q) (d : m ≤ (q+1)*q^2) (b : m + q^3*2 ≤ n) :
    m*q*2 + q^3 ≤ ex n 3 := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  have z : Fintype.card (F × F × F) = q^3 := by simp [s];ring
  have l : Fintype.card (F × F) = q^2 := by simp [s];ring
  have w := interpolate (n := n) (m := m) (q := q)
    (Parabola.reduced (F := F)) (by decide : 2 < 3)
    (by rw [z,l];ring) (by rwa [Fintype.card_option,s,l]) (by rwa [z])
  simpa only [z,show (2:ℕ).choose 2 = 1 by decide,mul_one] using w

theorem many [NeZero k] (h : IsPrimePow q) (v : k ≤ 5) (w : t < k)
    (d : m ≤ (q+1)*q^4) (b : m + q^5*t ≤ n) :
    m*q*t + q^5*t.choose 2 ≤ ex n k := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  have z : Fintype.card (Twist.Point F) = q^5 := by simp [Twist.Point,s];ring
  have l : Fintype.card (Twist.Index F) = q^4 := by simp [Twist.Index,s];ring
  have j := interpolate (f := Twist.label (F := F)) (n := n) (m := m) (q := q)
    (fun i _ a b => Twist.reduced i a (b.trans v)) w
    (by rw [z,l];ring) (by rwa [Fintype.card_option,s,l]) (by rwa [z])
  simpa only [z] using j

theorem eight (h : IsPrimePow q) (d : m ≤ (q+1)*q^4) (b : m + q^5*3 ≤ n) :
    m*q*3 + q^5*3 ≤ ex n 4 :=
  many h (by decide) (by decide) d b

theorem ten (h : IsPrimePow q) (d : m ≤ (q+1)*q^4) (b : m + q^5*4 ≤ n) :
    m*q*4 + q^5*6 ≤ ex n 5 :=
  many h (by decide) (by decide) d b

#print axioms six
#print axioms many
#print axioms eight
#print axioms ten
end Bounds572.Clique
