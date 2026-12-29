import ErdosGraph3.CubeWeightsPermute

/-!
# The four-bit substitution

Here is the two-coordinate refinement of Wang, Lemma 2.1,
in explicit Boolean form. The map selects two bits from
four inputs and copies the source value up to a sign.
We check the identity on each of the sixteen inputs, with
arbitrary weights and arbitrary source function.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

def twist (a b c d : Bool) : ℤ :=
  unit (if b = c ∧ c = d then a else (b && (!c) && d))

def chooseBit (a b c d : Bool) : Bool := !((b ^^ c) ^^ ((a ^^ b) && (c ^^ d)))

def pack (a b c d : Bool) (x : Word) := push a (push b (push c (push d x)))

def multiplier (x : Word) := twist (x 0) (x 1) (x 2) (x 3)

def select (x : Word) : Word :=
  let p := chooseBit (x 0) (x 1) (x 2) (x 3)
  let q := p ^^ x 0 ^^ x 1 ^^ x 2 ^^ x 3
  push p (push q (rest (rest (rest (rest x)))))

theorem mult_eval (a b c d : Bool) (x : Word) :
    multiplier (pack a b c d x) = twist a b c d := rfl

theorem select_eval (a b c d : Bool) (x : Word) :
    select (pack a b c d x) = push (chooseBit a b c d)
      (push (chooseBit a b c d ^^ a ^^ b ^^ c ^^ d) x) := rfl

theorem formula (a b c d : Bool) (x : Word) (k t : ℕ) (f : Word → ℤ) :
    op [t+k,t+k,k,k] (liftBy multiplier select f) (pack a b c d x) =
      multiplier (pack a b c d x) * op [t+k+k,t] f (select (pack a b c d x)) := by
  rw [mult_eval,select_eval]
  simp only [pack,op_push,op_nil,liftBy]
  have mv (i j l m : Bool) :
      multiplier (push i (push j (push l (push m x)))) = twist i j l m := rfl
  have sv (i j l m : Bool) :
      select (push i (push j (push l (push m x)))) = push (chooseBit i j l m)
        (push (chooseBit i j l m ^^ i ^^ j ^^ l ^^ m) x) := rfl
  simp only [mv,sv]
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [twist,chooseBit,unit] <;> ring

theorem pair_lift (k t : ℕ) : Lifts [t+k+k,t] [t+k,t+k,k,k] := by
  refine ⟨multiplier,select,fun _ => unit_sign _,fun f x => ?_⟩
  obtain ⟨a,x,rfl⟩ := decompose x
  obtain ⟨b,x,rfl⟩ := decompose x
  obtain ⟨c,x,rfl⟩ := decompose x
  obtain ⟨d,x,rfl⟩ := decompose x
  exact formula a b c d x k t f

theorem pair (e : a = b+d+d) (p : 0 < d) : Refines [a,b] [b+d,b+d,d,d] := by
  subst a
  exact ⟨by simp; ring,fun _ => by simp [p],pair_lift _ _⟩

end Weights

#print axioms Weights.formula
#print axioms Weights.pair_lift
#print axioms Weights.pair
end Bounds86
