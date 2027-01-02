import ErdosGraph3.SplitMomentProper

/-!
# Large deviations with all proper subproducts controlled

The statement has the normalization of the signed star
moment. Its final factor is independent of the small threshold
apart from the power of the individual lower bound.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {H : Type} [Fintype H] {m r q : ℕ}

variable {b : H → ℝ} {v : Fin q → H → ℝ} {a d K : ℝ}

theorem Good.force (g : Good b v a) (h : 0 < q) (p : 0 ≤ a)
    (x : 2^q * (1+d)*a ≤ |submass b v univ-1|) :
    a*d ≤ |joint b v| := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^q)
  linarith only [g.error h p,x]

theorem exceptional {B : S → H → ℝ} {V : S → Fin q → H → ℝ} {ρ : S → ℝ}
    (e : Even m) (n : 2 ≤ q) (u : 0 ≤ a) (w : a ≤ 1) (l : 0 ≤ d) (p : ∀ s, 0 ≤ ρ s)
    (t : ∀ s i, 0 ≤ spare (B s) (V s i)) (E : Finset S)
    (g : ∀ s ∈ E, Good (B s) (V s) a)
    (j : ∀ s ∈ E, 2^q * (1+d)*a ≤ |submass (B s) (V s) univ-1|)
    (k : (m:ℝ) ≤ a*r) (f : (m+r).choose m * |∑ s, ρ s * value m r (B s) (V s)| ≤ K) :
    (∑ s ∈ E, ρ s) * (d^m * ((1-a)^r)^q) ≤ K :=
  deviation e u (sub_nonneg.mpr w) l p t E
    (fun s h => (g s h).force (by omega) u (j s h))
    (fun s h => (g s h).spare n) k f

#print axioms Good.force
#print axioms exceptional
end Bounds562.Cubic
