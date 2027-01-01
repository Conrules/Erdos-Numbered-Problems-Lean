import ErdosGraph3.RamseySquarePaint

/-!
# Squaring the order for one unit of one target

At fixed uniformity at least five, multiply the two vertex
counts and increase only the red target by one. The unchanged
blue target can be any number greater than (r−2)². If both
inputs are extremal of the same order this squares their order.
-/

noncomputable section
namespace Bounds562.Step.Square
open Finset Bounds86
open scoped Classical

variable {V I : Type} {f : V → I} {S T U : Finset V} {D : Finset I}
  {k m n r d e l s : ℕ} {i j : I}

variable {c : Finset V → Bool} {b : Bool}

variable {J : Type} {A : Finset I → Bool} {B : Finset J → Bool}
  {X : Finset (I × J)} {C : Finset (I × J) → Bool}

def product (r : ℕ) (A : Finset I → Bool) (B : Finset J → Bool) :=
  paint r A B (fun X => decide (Near Prod.fst r X))

lemma rule (r : ℕ) (A : Finset I → Bool) (B : Finset J → Bool) :
    Rule Prod.fst r (product r A B) := by
  intro S _ a b
  rw [product,paint,if_neg b.ne,if_neg (show ¬ #(S.image Prod.fst) ≤ 1 by omega)]

theorem increase (p : 5 ≤ r) (x : r ≤ k)
    (a : Avoid A r k true) (u : Avoid B r k true) :
    Avoid (product r A B) r (k+1) true := by
  intro S e h
  have ⟨l,q⟩ := limits a u (by omega) h
  rcases (rule r A B).red p (by omega) h with b|⟨i,b⟩
  · omega
  have := q i
  omega

theorem preserve (p : 5 ≤ r) (x : (r-2)^2 < m)
    (a : Avoid A r m false) (u : Avoid B r m false) :
    Avoid (product r A B) r m false := by
  intro S e h
  have ⟨l,q⟩ := limits a u (by omega) h
  rcases (rule r A B).blue p (by omega) h with b|⟨i,b⟩
  · omega
  have := q i
  omega

theorem multiply (p : 5 ≤ r) (x : r ≤ k) (y : (r-2)^2 < m)
    (a : Off I r k m) (b : Off J r k m) : Off (I × J) r (k+1) m := by
  obtain ⟨A,h,t⟩ := a
  obtain ⟨B,v,w⟩ := b
  exact ⟨_,increase p x h v,preserve p y t w⟩

theorem square (p : 5 ≤ r) (x : r ≤ k) (y : (r-2)^2 < m) :
    (Ramsey r k m - 1)^2 ≤ Ramsey r (k+1) m - 1 := by
  have a := predecessor (by omega : 0 < k) (by omega : 0 < m) r
  have b := (multiply p x y a a).finite (W₀ := Fin ((Ramsey r k m - 1)^2))
    (by simp [sq])
  have := threshold.mp b
  omega

#print axioms increase
#print axioms preserve
#print axioms multiply
#print axioms square
end Bounds562.Step.Square
