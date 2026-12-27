import ErdosGraph3.Box8192
import ErdosGraph3.BoxThreeThousand
import ErdosGraph3.BoxBaselineCheck

/-!
# Erdős 609: a finite witness below half the ordinary dimension

At n=8192 the verified plan uses strictly less than 48.4% of
the ordinary cost and less than every cost given by Earlier.
This is a comparison with those recurrences, not a lower bound
on the number of colours required by arbitrary constructions.
-/

namespace Bounds609.Box

theorem finite3000 :
    ∃ k, 50*k < 27*Z 3000 1 ∧ 6001 ≤ f k := by
  exact ⟨1110660119955898,by have := baseline3000; omega,lower6001 le_rfl⟩

theorem finite8192 :
    ∃ k, 1000*k < 484*Z 8192 1 ∧
      (∀ d, Earlier 8192 1 d → 1000*k < 968*d) ∧ 16385 ≤ f k := by
  refine ⟨13473436398242676502,?_,?_,lower16385 le_rfl⟩
  · have := baseline8192
    omega
  · intro d hd
    have := previous8192 hd
    omega

#print axioms finite3000
#print axioms finite8192
end Bounds609.Box
