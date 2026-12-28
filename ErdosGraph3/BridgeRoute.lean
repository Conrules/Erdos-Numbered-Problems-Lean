import ErdosGraph3.BridgeHigh
import ErdosGraph3.PackPairs

/-!
# Dichotomy between small and large red codegrees

The outer parameter q gives a set of at least qF vertices with degree
at least F/2 into a set of maximum degree F. If all pairs in the smaller
set have codegree at most k, use the first packing theorem. Otherwise a
centre and a large independent set are available for the second.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}
variable [Fintype V] [Fintype W] {q p r L k : ℝ}

structure Route (X q p r L k : ℝ) (d : ℕ) : Prop where
  inner : LocalScale X p r ((d:ℝ)*L) d
  outer : Range X q r d
  wide : 4*(d:ℝ) ≤ p^2
  spread : 64*r^5 ≤ q
  first : ∀ F : ℝ, 0 ≤ F → X ≤ 8*q*F → 216*(d:ℝ)^2*X ≤ F^3
  pairs : ∀ F : ℝ, 0 ≤ F → X ≤ 3*(d:ℝ)*F → r^5*(1+k) ≤ F
  cap : 12*X ≤ k^2
  vol : X ≤ k*L
  lp : 0 < L
  kp : 0 ≤ k

lemma Route.low_pair [DecidableRel H.Adj] (a : Route N q p r L k d)
    (eq : Fintype.card V = N) (pos : 0 < N)
    (edges : 36864 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (far : N < 3*d*F) (red : ∀ x ∈ S, deg G S x ≤ F)
    (sub : B ⊆ S) (many : q*F ≤ #B)
    (cap : ∀ v ∈ B, ∀ z ∈ B, z ≠ v → (deg G (near G B v) z:ℝ) ≤ k) :
    Fits H G (core H N F) S := by
  have qp := a.outer.pp
  have rp := a.outer.rp
  have fp : (0:ℝ) < F := by
    have e : 0 < F := Nat.pos_of_ne_zero fun e => by simp [e] at far
    exact_mod_cast e
  have b := (mul_pos qp fp).trans_le many
  have sup (x : V) (hx : x ∈ B) : (deg G B x:ℝ) ≤ F :=
    Nat.cast_le.mpr ((deg_mono G sub x).trans (red x (sub hx)))
  apply Fits.mono (B := B) _ sub
  apply pack_pairs a.outer rfl b _ fp sup (by linarith) a.spread a.kp _ cap _
    (low.restrict (subset_univ _))
  · exact_mod_cast (card_le_univ B).trans_eq eq
  · linarith only [mul_le_mul_of_nonneg_left (a.pairs F fp.le (by exact_mod_cast far.le)) qp.le,
      many]
  have r : 4*r ≤ q := by
    linarith only [a.spread,le_self_pow₀
      (show 1 ≤ r by linarith [a.outer.reserve]) (by decide : 5 ≠ 0),rp]
  have s : (#(core H N F):ℝ) ≤ F := by
    exact_mod_cast (show #(core H N F) ≤ F by have := small_core H pos edges F; omega)
  linarith only [many,mul_le_mul_of_nonneg_right r fp.le,mul_le_mul_of_nonneg_right s rp.le]

#print axioms Route.low_pair
end Bounds567.Packing
