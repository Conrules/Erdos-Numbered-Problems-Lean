import ErdosGraph3.EvenTwistPack
import ErdosGraph3.EvenScaleGoal

/-!
# The ten-cycle case and a weaker power for eight-cycles

For C₁₀ we recover the classical coefficient 4 / 5^(6/5)
up to any fixed loss, at every sufficiently large order.
For C₈ the exponent here is 6/5. The conjecture asks for 5/4.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {m n k t q : ℕ}

open Filter SimpleGraph

theorem finite_ten (h : IsPrimePow q) (b : 5*q^5 ≤ n) : 4*q^6 ≤ ex n 5 := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  exact regular F (by decide) le_rfl s (by decide : 4 < 5) b

theorem extended_ten (h : IsPrimePow q) (b : 5*q^5+q^4 ≤ n) :
    4*(q+1)*q^5 ≤ ex n 5 := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  exact larger F (by decide) le_rfl s (by decide : 4 < 5) b

theorem finite_eight (h : IsPrimePow q) (b : 4*q^5 ≤ n) : 3*q^6 ≤ ex n 4 := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  exact regular F (by decide) (by decide) s (by decide : 3 < 4) b

theorem extended_eight (h : IsPrimePow q) (b : 4*q^5+q^4 ≤ n) :
    3*(q+1)*q^5 ≤ ex n 4 := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  exact larger F (by decide) (by decide) s (by decide : 3 < 4) b

theorem ten : Growth 5 5 4 :=
  growth (by decide) (by decide) (fun _ h _ b => finite_ten h b)

theorem erdos_572_five :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(1+1/(5:ℝ)) ≤ (extremalNumber n (cycleGraph (2*5)):ℝ) := by
  simpa only [Goal,Nat.cast_ofNat] using ten.goal (by decide) (by decide)

theorem eight {c : ℝ} (h : c < Bounds572.factor 4 3 5 6) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^((6:ℝ)/5) ≤ (extremalNumber n (cycleGraph 8):ℝ) := by
  have e := powers (G := fun n => ex n 4) (by decide) (by decide)
    (fun p i _ l => finite_eight ((isPrimePow_nat_iff p).mpr ⟨p,1,i,by decide,pow_one p⟩) l) h
  simpa only [Nat.cast_ofNat] using e

#print axioms finite_ten
#print axioms extended_ten
#print axioms finite_eight
#print axioms extended_eight
#print axioms ten
#print axioms erdos_572_five
#print axioms eight
end Bounds572.Twist
