import ErdosGraph3.CubeWeightsExpose

/-!
# Two copies of a power of two

Unlike a supply of auxiliary unit weights, a second copy of q
suffices to produce any target from 1 to q/2. The proof uses
three ranges after one copy of q is split into four halves.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

theorem split (k : ℕ) :
    Refines [2^(k+1)] [2^k,2^k,2^k,2^k] :=
  four (by rw [pow_succ]; omega) (by positivity)

theorem two_copies (k : ℕ) (p : 0 < a) (t : 2*a ≤ 2^k) :
    Expose [2^k,2^k] a := by
  induction k generalizing a with
  | zero => norm_num at t; omega
  | succ k ih =>
    let u := 2^k
    have e : 2^(k+1) = u+u := by unfold u; rw [pow_succ]; omega
    have l : a ≤ u := by omega
    refine Expose.before ?_ ((split k).cons (2^(k+1)))
    by_cases j : a = u
    · subst a
      exact (exposed u k [u,u]).keep _
    by_cases b : 2*a ≤ u
    · exact (ih p b).prepend [2^(k+1),u,u]
    by_cases m : 4*a ≤ 3*u
    · have z := ih (a := 2*a-u) (by omega) (by change 2*(2*a-u) ≤ u; omega)
      have v := z.average (a := a) (c := u) (by omega) (by omega)
      exact v.prepend [2^(k+1),u]
    have z := ih (a := u+u-2*a) (by omega) (by change 2*(u+u-2*a) ≤ u; omega)
    exact (z.append [u,u]).difference (by omega) p

def Range (w : List ℕ) (r : ℕ) := ∀ {b : ℕ}, 0 < b → 15*b ≤ r → Expose w b

theorem extend {m : ℕ} (p : Range w m) (l : m < 15*c)
    (base : ∀ {b : ℕ}, 0 < b → 2*b ≤ c → Expose (c::w) b)
    (t : 2*r ≤ 15*c+m) : Range (c::w) r := by
  intro b hb u
  rcases le_or_gt (2*b) c with e|e
  · exact base hb e
  have v := p (b := 2*b-c) (by omega) (by omega)
  exact v.average (by omega) (by omega)

end Weights

#print axioms Weights.split
#print axioms Weights.two_copies
#print axioms Weights.extend
end Bounds86
