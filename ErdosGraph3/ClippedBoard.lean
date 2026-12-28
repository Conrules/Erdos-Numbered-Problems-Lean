import ErdosGraph3.ClippedScore
import ErdosGraph3.ClippedContact

/-!
# A packing hypothesis using only adjacent codegrees

Only the degree and the size of the red subgraph in each open
neighbourhood enter the argument. A bound on the codegree of every
red edge suffices. The time parameter d counts earlier target neighbours.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {z i j : V}

structure Board (G : SimpleGraph V) (B : Finset V) (n D k : ℝ) : Prop where
  size : (#B:ℝ) = n
  np : 0 < n
  dp : 0 < D
  kn : 0 ≤ k
  red : ∀ i ∈ B, (deg G B i:ℝ) ≤ D
  local_edges : ∀ z ∈ B, ∑ i ∈ near G B z, (deg G (near G B z) i:ℝ) ≤ D*k

lemma board_of_edge (size : (#B:ℝ) = n) (np : 0 < n) (dp : 0 < D) (kn : 0 ≤ k)
    (red : ∀ i ∈ B, (deg G B i:ℝ) ≤ D)
    (edge : ∀ z ∈ B, ∀ i ∈ near G B z, (deg G (near G B z) i:ℝ) ≤ k) :
    Board G B n D k := by
  refine ⟨size,np,dp,kn,red,?_⟩
  intro z hz
  calc
    _ ≤ ∑ _i ∈ near G B z, k := sum_le_sum (edge z hz)
    _ = (deg G B z:ℝ) * k := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (red z hz) kn

def jump (n D M a : ℝ) := a/n * (8*D*M^3)
def pairTax (n D k M : ℝ) := 4*k*M^2 + 16*D^2*M^4/n
def rowTax (D M : ℝ) := 16*D/log M
def fee (n D k M a : ℝ) :=
  jump n D M a ^ 2 + a/n * (rowTax D M + pairTax n D k M)

structure Margin (n D k M a : ℝ) (d t : ℕ) : Prop where
  cap : 1 < M
  ap : 0 < a
  safe : 4*D*M ≤ n
  step : jump n D M a ≤ 1
  sites : 4*(t:ℝ)*M ≤ n
  drift : 16*(d:ℝ)*fee n D k M a ≤ a
  tests : (t:ℝ)*(1+t) ≤ exp (a/8)

lemma Margin.nonneg (q : Margin n D k M a d t) (b : Board G B n D k) :
    0 ≤ rowTax D M ∧ 0 ≤ pairTax n D k M ∧ 0 ≤ fee n D k M a := by
  have dp := b.dp
  have np := b.np
  have kn := b.kn
  have ap := q.ap
  have lp := log_pos q.cap
  unfold fee rowTax pairTax
  constructor
  · positivity
  constructor <;> positivity

#print axioms board_of_edge
#print axioms Margin.nonneg
end Bounds567.Packing.Clipped
