import ErdosGraph3.CubeSigningFaces

/-!
# A sharp inequality from the two possible degrees

With r of opposite parity to n, (height − r)² is at least
one. Its average slack and the alternating squares account
for the entire error. This is a two-color version of the
count in Wang's Proposition 6.1.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Signing

open Bounds86.Weights Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {x : Finset (Fin n)} {f : Word → ℤ}
  {g : Rules (Fin n)} {H : Graph n}

def slack (r : ℕ) (g : Rules (Fin n)) :=
  (uniform _).E (fun x => (height g x - r)^2 - 1)

theorem slack_eq (r : ℕ) (g : Rules (Fin n)) :
    slack r g = ((n:ℝ)-r)^2 - 4*(n-r : ℝ)*mean g + 4*second g - 1 := by
  have t (x) : (height g x - r)^2 - 1 = ((n:ℝ)-r)^2 -
      4*(n-r : ℝ)*holes g x + 4*(holes g x : ℝ)^2 - 1 := by
    rw [height_eq,missing]
    ring
  simp only [slack,t,(uniform _).sub,(uniform _).add,(uniform _).left,
    (uniform _).const,mean,second]

theorem cost (b : Blind univ g) (r : ℕ) :
    area g + area (other g) + (r:ℝ)^2 + 2*r*n =
      4*r*mass g + 1 + slack r g + pairs (alternates g) univ := by
  rw [Chroma.identity b,slack_eq,mass,presence]
  ring

theorem unit_distance (h : n%2 ≠ r%2) (g : Rules (Fin n)) (x : Finset (Fin n)) :
    0 ≤ (height g x - r)^2 - 1 := by
  have e : height g x - r = (((n:ℤ)-2*holes g x-r : ℤ) : ℝ) := by
    rw [height_eq,missing]
    push_cast
    ring
  rw [e]
  have u : (n:ℤ)-2*holes g x-r ≤ -1 ∨ 1 ≤ (n:ℤ)-2*holes g x-r := by omega
  have t : (0:ℤ) ≤ ((n:ℤ)-2*holes g x-r)^2 - 1 := by
    rcases u with a|a <;> nlinarith only [a]
  exact_mod_cast t

theorem slack_nn (h : n%2 ≠ r%2) (g : Rules (Fin n)) : 0 ≤ slack r g :=
  (uniform _).nnE (unit_distance h g)

theorem stripes_nn (g : Rules (Fin n)) : 0 ≤ pairs (alternates g) univ := by
  unfold pairs alternates prob
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (uniform _).nnE fun _ => ind_nn _

theorem Short.exact (e : Short r g) : slack r g = 0 := by
  have v (x) : (height g x - r)^2 - 1 = 0 := by
    rcases e x with t|t <;> rw [t] <;> ring
  exact constant_mean _ v

theorem slack_zero (h : n%2 ≠ r%2) : slack r g = 0 ↔ Short r g := by
  refine ⟨fun e x => ?_,Short.exact⟩
  have w := (zero_mean (unit_distance h g)).mp e x
  have u : (height g x - ((r:ℝ)-1))*(height g x - ((r:ℝ)+1)) = 0 := by
    linarith only [w]
  simpa only [mul_eq_zero,sub_eq_zero] using u

end Signing

#print axioms Signing.cost
#print axioms Signing.unit_distance
#print axioms Signing.slack_zero
end Bounds86
