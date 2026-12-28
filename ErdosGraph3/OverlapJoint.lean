import ErdosGraph3.OverlapPair

/-!
# Joint tests for all deferred pairs

The shared count includes only previously placed neighbours. Use the
actual count, also on the diagonal. A step affecting exactly one entry
is a single-row update. Two adjacent entries share the new constraint.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a K : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

def joint (H : SimpleGraph W) (T : Finset W) (y v : W) := deg H (near H T y) v

def watch (H : SimpleGraph W) (T : Finset W) (B : Finset V) (n D J M a : ℝ)
    (w : W → V → ℝ) (y v : W) :=
  pairPrice B n D J M a (deg H T y) (deg H T v) (joint H T y v) (w y) (w v)

lemma joint_more (hx : x ∉ T) (e : H.Adj x y) (l : H.Adj x v) :
    joint H (insert x T) y v = joint H T y v + 1 := by
  have r : near H (insert x T) y = insert x (near H T y) := by
    ext u
    by_cases p : u = x
    · simp [p,e.symm]
    · simp [p]
  rw [joint,r,joint,deg_more (by simp [hx]) l]

lemma joint_same (T : Finset W) (ne : ¬ (H.Adj x y ∧ H.Adj x v)) :
    joint H (insert x T) y v = joint H T y v := by
  have r : near H (near H (insert x T) y) v = near H (near H T y) v := by
    ext u
    by_cases p : u = x
    · have h : ¬ (H.Adj y x ∧ H.Adj v x) := fun e => ne ⟨e.1.symm,e.2.symm⟩
      simp only [mem_near,p,mem_insert]
      tauto
    · simp [p]
  rw [joint,joint,deg,deg,r]

lemma Law.Light.watch_le (h : P.Light G n D M) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (hx : x ∉ T)
    (bw : Bounded B (w y) M) (bu : Bounded B (w v) M) :
    P.avg (fun z => watch H (insert x T) B n D J M a (updateRows P H G w x z) y v) ≤
      watch H T B n D J M a w y v := by
  unfold watch
  by_cases e : H.Adj x y
  · by_cases l : H.Adj x v
    · simp only [updateRows,if_pos e,if_pos l,deg_more hx e,deg_more hx l,joint_more hx e l]
      exact h.pair_two host q bw bu _ _ _
    · rw [joint_same T (show ¬ (H.Adj x y ∧ H.Adj x v) from fun g => l g.2)]
      simp only [updateRows,if_pos e,if_neg l,deg_more hx e,deg_same l]
      exact h.pair_one host q bw bu _ _ _
  rw [joint_same T (show ¬ (H.Adj x y ∧ H.Adj x v) from fun g => e g.1)]
  by_cases l : H.Adj x v
  · simp only [updateRows,if_neg e,if_pos l,deg_same e,deg_more hx l]
    simpa only [pair_swap B n D J M a (deg H T y)] using
      (show P.avg (fun z => pairPrice B n D J M a (deg H T v + 1) (deg H T y)
        (joint H T y v) (P.row G (w v) z) (w y)) ≤ pairPrice B n D J M a
        (deg H T v) (deg H T y) (joint H T y v) (w v) (w y) from
          h.pair_one host q bu bw _ _ _)
  simp only [updateRows,if_neg e,if_neg l,deg_same e,deg_same l,P.constant,le_refl]

#print axioms joint_more
#print axioms Law.Light.watch_le
end Bounds567.Packing
