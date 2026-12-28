import ErdosGraph3.CubeFlagsAverage
import ErdosGraph3.CubeFlagsGram

/-!
# Evaluating a valid certificate

Sum the two incident square indicators and the root-edge
indicator. Retain the constant shift and the positive form
until after averaging over all ordered triples.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Flags

variable {V : Type*} [LinearOrder V] [Fintype V] {f : Rules V}
  {i j k : V} {x : Finset V} {T : Test} {L A B C : ℕ} {l : Factors}

open Bounds86.Dense

omit [Fintype V] in
theorem face_bit (f : Rules V) (i j : V) (x : Finset V) :
    (face (bit f i x) (bit f j x) (bit f j (toggle i x)) (bit f i (toggle j x)) : ℝ) =
      ind (both f i j x) := by
  simp [face,bit,ind,both,twin_iff,and_assoc,and_left_comm,and_comm]

omit [Fintype V] [LinearOrder V] in
theorem edge_bit (f : Rules V) (i : V) (x : Finset V) :
    (if bit f i x then (1:ℝ) else 0) = edge f i x := by simp [bit,edge,ind]

omit [Fintype V] in
theorem bill_eq (r : Represents T L A B C l) (f : Rules V) (i j k : V) (x : Finset V) :
    bill T f i j k x - L + localForm l f i j k x =
      A * (ind (both f i j x) + ind (both f i k x)) - 2 * (B:ℝ) * edge f i x + 2 * (C:ℝ) := by
  have u := congrArg (Int.cast (R := ℝ)) (r (bit f i x)
    (bit f j x) (bit f j (toggle i x)) (bit f i (toggle j x))
    (bit f k x) (bit f k (toggle i x)) (bit f i (toggle k x)))
  push_cast at u
  rw [face_bit,face_bit,edge_bit] at u
  exact u

theorem charge_eq (r : Represents T L A B C l) (f : Rules V) (i j k : V) :
    charge T f i j k - L + gain l f i j k =
      A * (whole f i j + whole f i k) - 2 * (B:ℝ) * present f i + 2 * (C:ℝ) := by
  have u := (uniform V).congr (bill_eq r f i j k)
  simp only [(uniform _).add,(uniform _).sub,(uniform _).left,(uniform _).const] at u
  exact u

theorem triple_eq (r : Represents T L A B C l) {n : ℕ} (g : Rules (Fin n)) :
    triples (charge T g) - (n:ℝ)^3 * L + triples (gain l g) =
      2 * n * ((A:ℝ) * pairs (whole g) univ - B * n * (n - mean g) + C * n^2) := by
  have u : triples (fun i j k => charge T g i j k - L + gain l g i j k) =
      triples (fun i j k => A * (whole g i j + whole g i k) -
        2 * (B:ℝ) * present g i + 2 * (C:ℝ)) := by
    exact congrArg triples (funext fun i => funext fun j => funext fun k => charge_eq r g i j k)
  simp only [triples,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,presence] at u
  unfold triples pairs
  linarith only [u]

end Flags

#print axioms Flags.bill_eq
#print axioms Flags.charge_eq
#print axioms Flags.triple_eq
end Bounds86
