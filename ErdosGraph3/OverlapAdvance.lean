import ErdosGraph3.OverlapStart

/-!
# Preserving all tests simultaneously

The overlap estimate used in the occupation test is for the old rows.
Only after taking this expectation do we spend a new constraint. Delete
all tests involving the vertex just placed.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a K : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

lemma Ledger.advance (s : Ledger H G B n D J M a t T (insert x R) f w)
    (host : Host G B n D J) (q : Capacity n D J M a K d t)
    (hx : x ∉ T) (nx : x ∉ R) (lo : ∀ v ∈ insert x R, deg H T v ≤ d)
    (h : P.Light G n D M) (point : ∀ z ∈ B, P.p z * n ≤ 2 * w x z) (hy : y ∈ R) :
    P.avg (fun z => invoice H G B n D J M a (insert x T) R (Function.update f x z)
      (updateRows P H G w x z) y) ≤ invoice H G B n D J M a T (insert x R) f w y := by
  have here : x ∈ insert x R := mem_insert_self ..
  have iy : y ∈ insert x R := mem_insert_of_mem hy
  have bw := s.bound host q iy (lo y iy)
  have cap := pair_limit host q (lo y iy) (lo x here) ((s.parts iy).2.2 x here)
  unfold invoice
  rw [P.add,P.add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · by_cases e : H.Adj x y
    · simp only [updateRows,if_pos e,deg_more hx e]
      exact h.price_le host q.single bw (s.bal host q iy (lo y iy)) _
    simp only [updateRows,if_neg e,deg_same e,P.constant,le_refl]
  · exact h.occupation_le host q hx s.placed.sub bw point cap
  · rw [P.swap R (fun z v => watch H (insert x T) B n D J M a
        (updateRows P H G w x z) y v),sum_insert nx]
    refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ watch H T B n D J M a w y x
      from (exp_pos _).le))
    apply sum_le_sum
    intro v hv
    have iv : v ∈ insert x R := mem_insert_of_mem hv
    exact h.watch_le host q hx bw (s.bound host q iv (lo v iv))

#print axioms Ledger.advance
end Bounds567.Packing
