import ErdosGraph3.CubeWeightsPair

/-!
# Splitting a weight and preserving primitivity

A zero second weight gives the one-coordinate refinement.
For the final descent to unit weights, every common divisor
after one of the substitutions divides the old weights.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

theorem dummy (a : ℕ) : Lifts [a] [a,0] := by
  refine ⟨fun _ => 1,id,fun _ => Or.inl rfl,fun f x => ?_⟩
  obtain ⟨b,y,rfl⟩ := decompose x
  obtain ⟨c,z,rfl⟩ := decompose y
  simp [op_push,liftBy]

theorem four (e : a = b+b) (p : 0 < b) : Refines [a] [b,b,b,b] := by
  subst a
  refine ⟨by simp; ring,fun _ => by simp [p],?_⟩
  exact (dummy _).trans (by simpa using pair_lift b 0)

def Primitive (w : List ℕ) :=
  ∀ d : ℕ, Odd d → (∀ a ∈ w, d ∣ a) → d = 1

theorem Primitive.perm (p : Primitive w) (h : List.Perm w v) : Primitive v :=
  fun e o t => p e o fun a b => t a (h.mem_iff.mp b)

theorem Primitive.four (p : Primitive (a::w)) (e : a = b+b) :
    Primitive (b::b::b::b::w) := by
  subst a
  intro d o h
  have g := h b (by simp)
  refine p d o fun u z => ?_
  rcases List.mem_cons.mp z with rfl|t
  · exact dvd_add g g
  exact h _ (by simp [t])

theorem Primitive.pair (p : Primitive (a::b::w)) (e : a = b+d+d) :
    Primitive ((b+d)::(b+d)::d::d::w) := by
  subst a
  intro r o h
  have g := h (b+d) (by simp)
  have v := h d (by simp)
  refine p r o fun u z => ?_
  simp only [List.mem_cons] at z
  rcases z with rfl|rfl|t
  · exact dvd_add g v
  · simpa using Nat.dvd_sub g v
  exact h _ (by simp [t])

theorem length_le (p : Positive w) : w.length ≤ energy w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨u,v⟩ := positive_cons.mp p
    have l := ih v
    have t : 0 < a^2 := by positivity
    rw [List.length_cons,energy_cons]
    omega

end Weights

#print axioms Weights.dummy
#print axioms Weights.four
#print axioms Weights.Primitive.pair
#print axioms Weights.Primitive.four
#print axioms Weights.length_le
end Bounds86
