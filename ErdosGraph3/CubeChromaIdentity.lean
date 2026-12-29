import ErdosGraph3.CubeChromaLocal

/-!
# A degree identity for two-colored squares

The monochromatic probability with replacement is the second
moment of the signed degree, divided by n², plus the probability
that the two pairs of opposite edges have distinct solid colors.
This identity keeps the extra term from alternating squares.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Chroma

open Bounds86.Shape Bounds86.Dense

variable {n m : ℕ} {f g : Rules (Fin n)} {i j : Fin n} {x : Finset (Fin n)}
  {b u v : ℝ}

def stripe (a b c d : Prop) := (a ↔ b) ∧ (c ↔ d) ∧ ¬(a ↔ c)

theorem face (a b c d : Prop) :
    ind ((a ∧ b) ∧ c ∧ d) + ind ((¬a ∧ ¬b) ∧ ¬c ∧ ¬d) =
      (ind a+ind b)*(ind c+ind d) - (ind a+ind b) - (ind c+ind d) + 1 +
        ind (stripe a b c d) := by
  by_cases t : a <;> by_cases u : b <;> by_cases v : c <;> by_cases w : d <;>
    norm_num [stripe,ind,t,u,v,w]

def stripedPair (f : Rules (Fin n)) (i j : Fin n) (x : Finset (Fin n)) :=
  stripe (f i x = 1) (f i (toggle j x) = 1) (f j x = 1) (f j (toggle i x) = 1)

def alternates (f : Rules (Fin n)) (i j : Fin n) := prob (stripedPair f i j)

theorem local_identity (f : Rules (Fin n)) (i j : Fin n) (x : Finset (Fin n)) :
    ind (both f i j x) + ind (both (other f) i j x) =
      (edge f i x + edge f i (toggle j x))*(edge f j x + edge f j (toggle i x)) -
      (edge f i x + edge f i (toggle j x)) - (edge f j x + edge f j (toggle i x)) + 1 +
      ind (stripedPair f i j x) := by
  simp only [both,twin_iff,other_one]
  exact face _ _ _ _

theorem pair_identity (h : Blind univ f) (i j : Fin n) :
    whole f i j + whole (other f) i j =
      4*adjacent f i j - 2*present f i - 2*present f j + 1 + alternates f i j := by
  have w := (uniform _).congr (local_identity f i j)
  rw [(uniform _).add,(uniform _).add,(uniform _).add,(uniform _).sub,(uniform _).sub,
    adjacent_mean h,(uniform _).add,(uniform _).add,mean_toggle j (edge f i),
    mean_toggle i (edge f j),(uniform _).const] at w
  unfold whole present alternates prob
  linarith only [w]

theorem identity (h : Blind univ f) :
    area f + area (other f) = (2*mass f - n)^2 +
      4*(second f - mean f ^ 2) + pairs (alternates f) univ := by
  have w : area f + area (other f) = ∑ i, ∑ j, (4*adjacent f i j - 2*present f i -
      2*present f j + 1 + alternates f i j) := by
    simp only [area,pairs,← pair_identity h,sum_add_distrib]
  have t := wedges f
  unfold pairs at t
  rw [mass,presence]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,presence] at w
  unfold pairs
  linarith only [t,w]

theorem bound (h : Blind univ f) : (2*mass f - n)^2 ≤ area f + area (other f) := by
  have t : mean f ^ 2 ≤ second f := (uniform _).sq _
  have a : 0 ≤ pairs (alternates f) univ := by
    unfold pairs alternates prob
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (uniform _).nnE fun _ => ind_nn _
  linarith only [identity h,t,a]

end Chroma

#print axioms Chroma.face
#print axioms Chroma.pair_identity
#print axioms Chroma.identity
#print axioms Chroma.bound
end Bounds86
