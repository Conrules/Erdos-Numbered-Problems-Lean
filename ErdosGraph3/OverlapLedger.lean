import ErdosGraph3.OverlapOccupation

/-!
# A single sum of all the exponential tests

Each unplaced vertex contributes its original tests, one test on the
occupied set and one per unplaced partner, including itself. The budget
is based on the initial values, with no loss from subsequent choices.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a K : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

def invoice (H : SimpleGraph W) (G : SimpleGraph V) (B : Finset V)
    (n D J M a : ℝ) (T R : Finset W) (f : W → V) (w : W → V → ℝ) (y : W) :=
  price G B n D J M a (deg H T y) (w y) + occupation H T n D J M a f w y +
    ∑ v ∈ R, watch H T B n D J M a w y v

structure Ledger (H : SimpleGraph W) (G : SimpleGraph V) (B : Finset V)
    (n D J M a : ℝ) (t : ℕ) (T R : Finset W) (f : W → V) (w : W → V → ℝ) : Prop where
  placed : Placed H G B T f
  live : ∀ y ∈ R, Live H G B n D T f y (w y)
  total : ∑ y ∈ R, invoice H G B n D J M a T R f w y ≤ budget n t

lemma invoice_nonneg : 0 ≤ invoice H G B n D J M a T R f w y :=
  add_nonneg (add_nonneg (price_nonneg ..) (exp_pos _).le)
    (sum_nonneg fun _ _ => (exp_pos _).le)

lemma Ledger.parts (s : Ledger H G B n D J M a t T R f w) (hy : y ∈ R) :
    price G B n D J M a (deg H T y) (w y) ≤ budget n t ∧
    occupation H T n D J M a f w y ≤ budget n t ∧
    ∀ v ∈ R, watch H T B n D J M a w y v ≤ budget n t := by
  have r := (single_le_sum (f := invoice H G B n D J M a T R f w)
    (fun _ _ => invoice_nonneg) hy).trans s.total
  have p : 0 ≤ ∑ v ∈ R, watch H T B n D J M a w y v := sum_nonneg fun _ _ => (exp_pos _).le
  have e : 0 ≤ occupation H T n D J M a f w y := (exp_pos _).le
  have l : 0 ≤ price G B n D J M a (deg H T y) (w y) := price_nonneg ..
  unfold invoice at r
  refine ⟨by linarith only [p,r,e],by linarith only [p,r,l],?_⟩
  intro v hv
  exact (single_le_sum (f := watch H T B n D J M a w y)
    (fun _ _ => (exp_pos _).le) hv).trans (by linarith only [r,l,e])

lemma Ledger.bound (s : Ledger H G B n D J M a t T R f w) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (hy : y ∈ R) (lo : deg H T y ≤ d) : Bounded B (w y) M := by
  intro u hu
  obtain ⟨p,b⟩ := (s.live y hy).range u hu
  have dp := host.dp
  have np := host.pos
  exact ⟨p,b.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr lo) (by positivity))).trans q.single.point)⟩

lemma Ledger.bal (s : Ledger H G B n D J M a t T R f w) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (hy : y ∈ R) (lo : deg H T y ≤ d) :
    Balanced G B n D (w y) :=
  balance_exp host q.single lo (q.mid (s.parts hy).1)

lemma Placed.sub (h : Placed H G B T f) : T.image f ⊆ B := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact h.inside _ hu

#print axioms Ledger.parts
#print axioms Ledger.bal
end Bounds567.Packing
