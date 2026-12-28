import ErdosGraph3.CubeFlagsRoot

/-!
# Sum of squares at the two endpoints of an edge

A factor is a function of the four bits in a rooted square.
It is summed over a free second direction, squared, and added
at both endpoints of the root edge. These are true sums of
squares because the two free directions may coincide.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Flags

variable {V : Type*} [LinearOrder V] [Fintype V] {f : Rules V}
  {i j k : V} {x : Finset V} {T : Test} {L A B C : ℕ} {l : Factors}

def localForm (l : Factors) (f : Rules V) (i j k : V) (x : Finset V) : ℝ :=
  gram l (bit f i x) (bit f j x) (bit f j (toggle i x)) (bit f i (toggle j x))
    (bit f k x) (bit f k (toggle i x)) (bit f i (toggle k x))

def near (u : Row) (f : Rules V) (i : V) (x : Finset V) (j : V) : ℝ :=
  u (bit f i x) (bit f j x) (bit f j (toggle i x)) (bit f i (toggle j x))

def far (u : Row) (f : Rules V) (i : V) (x : Finset V) (j : V) : ℝ :=
  u (bit f i x) (bit f j (toggle i x)) (bit f j x) (bit f i (toggle j x))

omit [Fintype V] in
theorem cons (w : ℕ) (u : Row) (l : Factors) (f : Rules V) (i j k : V) (x : Finset V) :
    localForm ((w,u)::l) f i j k x =
      w * (near u f i x j * near u f i x k + far u f i x j * far u f i x k) +
        localForm l f i j k x := by
  unfold localForm near far
  rw [gram]
  push_cast
  rfl

theorem local_nn (l : Factors) (f : Rules V) (i : V) (x : Finset V) :
    0 ≤ ∑ j, ∑ k, localForm l f i j k x := by
  induction l with
  | nil => simp [localForm,gram]
  | cons v l ih =>
    obtain ⟨w,u⟩ := v
    simp only [cons,sum_add_distrib,← mul_sum,← sum_mul]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))) ih

def gain (l : Factors) (f : Rules V) (i j k : V) :=
  (uniform V).E (localForm l f i j k)

theorem gain_nn (l : Factors) (f : Rules V) (i : V) : 0 ≤ ∑ j, ∑ k, gain l f i j k := by
  have u := (uniform V).nnE (local_nn l f i)
  rw [mean_sum univ (fun j x => ∑ k, localForm l f i j k x)] at u
  simp only [mean_sum univ (fun k x => localForm l f i _ k x)] at u
  exact u

end Flags

#print axioms Flags.cons
#print axioms Flags.local_nn
#print axioms Flags.gain_nn
end Bounds86
