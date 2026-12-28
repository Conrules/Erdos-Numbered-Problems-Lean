import ErdosGraph3.ClippedRow
import ErdosGraph3.ClippedPair

/-!
# Partial copies for bounded entropy scores

The pair bound concerns a pair of future vertices. No condition on the
future degree of a vertex is used in this step.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D k M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

def rowBill (H : SimpleGraph W) (G : SimpleGraph V) (B : Finset V)
    (n D k M a : ℝ) (T R : Finset W) (w : W → V → ℝ) (y : W) :=
  creditTest B n D k M a (deg H T y) (w y) +
    ∑ v ∈ R, edgeTest G B n D k M a (deg H T y) (deg H T v) (w y) (w v)

structure Plan (H : SimpleGraph W) (G : SimpleGraph V) (B : Finset V)
    (n D k M a : ℝ) (t : ℕ) (T R : Finset W) (f : W → V) (w : W → V → ℝ) : Prop where
  placed : Placed H G B T f
  sites : ∀ y ∈ R, Sites B (w y) M
  valid : ∀ y ∈ R, ∀ z ∈ B, 0 < w y z → ∀ x ∈ T, H.Adj x y → ¬G.Adj (f x) z
  total : ∑ y ∈ R, rowBill H G B n D k M a T R w y ≤ (t:ℝ)*(1+t)

lemma nonneg : 0 ≤ rowBill H G B n D k M a T R w y :=
  add_nonneg (exp_pos _).le (sum_nonneg fun _ _ => (exp_pos _).le)

lemma Plan.parts (s : Plan H G B n D k M a t T R f w) (hy : y ∈ R) :
    creditTest B n D k M a (deg H T y) (w y) ≤ (t:ℝ)*(1+t) ∧
    ∀ v ∈ R, edgeTest G B n D k M a (deg H T y) (deg H T v) (w y) (w v) ≤ (t:ℝ)*(1+t) := by
  have r := (single_le_sum (f := rowBill H G B n D k M a T R w)
    (fun _ _ => nonneg) hy).trans s.total
  unfold rowBill at r
  refine ⟨(le_add_of_nonneg_right (sum_nonneg fun _ _ => (exp_pos _).le)).trans r,?_⟩
  intro v hv
  have sub := (le_add_of_nonneg_left (exp_pos _).le).trans r
  exact (single_le_sum
    (f := fun u => edgeTest G B n D k M a (deg H T y) (deg H T u) (w y) (w u))
    (fun _ _ => (exp_pos _).le) hv).trans sub

def nextRows (P : Law B) (H : SimpleGraph W) (G : SimpleGraph V) (M : ℝ)
    (w : W → V → ℝ) (x : W) (z : V) (y : W) :=
  if H.Adj x y then clip P G M (w y) z else w y

#print axioms Plan.parts
end Bounds567.Packing.Clipped
