import ErdosGraph3.ClippedStart

/-!
# Joint progress of the tests

The charge for each deferred row includes all ordered pairs with that
row as first endpoint. The pair with the vertex being placed controls
the single-row score test.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D k M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

lemma Choice.later (h : Choice P G n D M (w x)) (b : Board G B n D k)
    (q : Margin n D k M a d t) (hx : x ∉ T)
    (bw : Bounded B (w y) M) (bu : Bounded B (w v) M) :
    P.avg (fun z => edgeTest G B n D k M a (deg H (insert x T) y) (deg H (insert x T) v)
      (nextRows P H G M w x z y) (nextRows P H G M w x z v)) ≤
      edgeTest G B n D k M a (deg H T y) (deg H T v) (w y) (w v) := by
  by_cases e : H.Adj x y
  · by_cases l : H.Adj x v
    · simp only [nextRows,if_pos e,if_pos l,deg_more hx e,deg_more hx l]
      exact h.edge_two b q bw bu _ _
    simp only [nextRows,if_pos e,if_neg l,deg_more hx e,deg_same l]
    exact h.edge_one b q bw bu _ _
  by_cases l : H.Adj x v
  · simp only [nextRows,if_neg e,if_pos l,deg_same e,deg_more hx l]
    simpa only [swap_test G B n D k M a (deg H T y)] using
      h.edge_one b q bu bw (deg H T v) (deg H T y)
  simp only [nextRows,if_neg e,if_neg l,deg_same e,deg_same l,P.constant,le_refl]

lemma Plan.advance (s : Plan H G B n D k M a t T (insert x R) f w)
    (b : Board G B n D k) (q : Margin n D k M a d t)
    (hx : x ∉ T) (nx : x ∉ R) (lo : ∀ v ∈ insert x R, deg H T v ≤ d)
    (h : Choice P G n D M (w x)) (hy : y ∈ R) :
    P.avg (fun z => rowBill H G B n D k M a (insert x T) R (nextRows P H G M w x z) y) ≤
      rowBill H G B n D k M a T (insert x R) w y := by
  have here : x ∈ insert x R := mem_insert_self ..
  have iy : y ∈ insert x R := mem_insert_of_mem hy
  have sy := s.sites y iy
  have cap := light b q (lo y iy) (lo x here) ((s.parts iy).2 x here)
  unfold rowBill
  rw [P.add]
  apply add_le_add
  · by_cases e : H.Adj x y
    · simp only [nextRows,if_pos e,deg_more hx e]
      exact h.credit_le b q sy cap _
    simp only [nextRows,if_neg e,deg_same e,P.constant,le_refl]
  rw [P.swap R (fun z v => edgeTest G B n D k M a
    (deg H (insert x T) y) (deg H (insert x T) v)
    (nextRows P H G M w x z y) (nextRows P H G M w x z v)),sum_insert nx]
  refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ edgeTest G B n D k M a
    (deg H T y) (deg H T x) (w y) (w x) from (exp_pos _).le))
  exact sum_le_sum fun v hv => h.later b q hx sy.bound (s.sites v (mem_insert_of_mem hv)).bound

#print axioms Choice.later
#print axioms Plan.advance
end Bounds567.Packing.Clipped
