import ErdosGraph3.SplitMomentPlain

/-!
# Reading a duplicated kernel as a simple product

A pointwise bound and an injective encoding of the three groups
of variables suffice. The old factors and their fresh copies can
be indexed by any finite set. No estimate on the full integral
is required in this representation.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Bounds562.Star Bounds562.Star.Delete Split

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L D E δ θ η p ε : ℝ} {N : Net S}

def Net.term (N : Net S) (w : S → ℝ) (v : S × N.X × N.Y) :=
  w v.1 * (N.μ v.1 v.2.1 * N.ν v.1 v.2.2 * N.W v.1 v.2.1 v.2.2)

theorem Net.sum_term (N : Net S) (w : S → ℝ) :
    N.mass w = ∑ v, N.term w v := by
  simp only [Net.mass,Net.slice,Cubic.integral,Net.term,Fintype.sum_prod_type,Finset.mul_sum]

structure Layout (w : S → ℝ) (N : Net S) where
  I : Type
  X : Type
  [ci : Fintype I]
  [di : DecidableEq I]
  [cx : Fintype X]
  A : I → Law X
  U : Finset (Finset I)
  T : Finset (Finset I)
  G : Finset I → (I → X) → ℝ
  W : Finset I → (I → X) → ℝ
  embed : S × N.X × N.Y ↪ (I → X)
  cover : ∀ v, N.term w v ≤ productLaw A (embed v) *
    (layers W T (embed v) * layers G U (embed v))

attribute [instance] Layout.ci Layout.di Layout.cx

namespace Layout

variable (z : Layout w N)

theorem bound (a : Simple z.U 2 z.G L) (b : Simple z.T 3 z.W D) :
    N.mass w ≤ plain z.A z.G z.W z.U z.T := by
  let f (x : z.I → z.X) := productLaw z.A x * (layers z.W z.T x * layers z.G z.U x)
  rw [Net.sum_term]
  calc
    _ ≤ ∑ v, f (z.embed v) := sum_le_sum fun v _ => z.cover v
    _ = ∑ x ∈ univ.map z.embed, f x := (sum_map _ _ _).symm
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => mul_nonneg ((productLaw z.A).pos x)
        (mul_nonneg (b.nonneg x) (a.nonneg x)))
    _ = _ := rfl

end Layout

#print axioms Net.sum_term
#print axioms Layout.bound
end Bounds562.Cubic
