import ErdosGraph3.PackStars
import ErdosGraph3.PackHost
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A fourth-moment certificate for the host

Both K₃,₃-free and cube-free graphs are K₄,₄-free. Apply the star
count with four leaves to each neighbourhood and use Cauchy–Schwarz.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {B U : Finset V} {n X D : ℝ}

lemma Restricted.fourth (h : Restricted G 4 3) (ord : (#B:ℝ) ≤ X)
    (size : (#U:ℝ) ≤ D) (big : X ≤ D^4) :
    ∑ z ∈ B, (deg G U z : ℝ)^4 ≤ 1600 * D^4 := by
  have a : ∑ z ∈ B, (deg G U z : ℝ)^4 ≤
      2^4 * (#U:ℝ)^4 * 3 + (#B:ℝ) * 6^4 := by
    exact_mod_cast h.moment B U
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) size 4
  linarith only [a,b,ord,big,show 0 ≤ D^4 by positivity]

lemma Restricted.squares (h : Restricted G 4 3) (ord : (#B:ℝ) ≤ X)
    (size : (#U:ℝ) ≤ D) (big : X ≤ D^4) :
    ∑ z ∈ B, (deg G U z : ℝ)^2 ≤ (40 * √X) * D^2 := by
  have xp := (Nat.cast_nonneg _).trans ord
  have c := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun z => (deg G U z:ℝ)^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    ← pow_mul,show 2*2=4 by rfl] at c
  have b := c.trans (mul_le_mul ord (h.fourth ord size big)
    (sum_nonneg (by intros; positivity)) xp)
  have e : ((40 * √X)*D^2)^2 = X * (1600 * D^4) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt xp]
    ring
  rw [← e] at b
  exact le_of_sq_le_sq b (by positivity)

lemma Restricted.host (h : Restricted G 4 3) (sz : (#B:ℝ) = n) (np : 0 < n)
    (ord : n ≤ X) (dp : 0 < D) (red : ∀ z ∈ B, (deg G B z:ℝ) ≤ D)
    (spread : D^2 ≤ n * (40 * √X)) (big : X ≤ D^4) :
    Host G B n D (40 * √X) :=
  ⟨sz,np,dp,red,spread,fun v hv => h.squares (sz.trans_le ord) (red v hv) big⟩

#print axioms Restricted.fourth
#print axioms Restricted.host
end Bounds567.Packing
