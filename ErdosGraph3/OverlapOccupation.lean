import ErdosGraph3.OverlapCharge

/-!
# The occupied-set test through one placement

If x is adjacent to y, its chosen site updates the y row as well as
the occupied set. Otherwise only the occupied set changes. The same
allowance from the two-step walks pays for both possibilities.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a K : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

lemma image_more (hx : x ∉ T) (f : W → V) (z : V) :
    (insert x T).image (Function.update f x z) = insert z (T.image f) := by
  rw [image_insert,Function.update_self]
  congr 1
  apply image_congr
  intro u hu
  exact Function.update_of_ne (show u ≠ x from fun e => hx (e ▸ hu)) ..

def occupation (H : SimpleGraph W) (T : Finset W) (n D J M a : ℝ)
    (f : W → V) (w : W → V → ℝ) (y : W) :=
  spent (T.image f) n J M a (deg H T y) (credit H T n D M y) (w y)

lemma Law.Light.occupation_le (h : P.Light G n D M) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (hx : x ∉ T)
    (sub : T.image f ⊆ B) (bw : Bounded B (w y) M)
    (point : ∀ z ∈ B, P.p z * n ≤ 2 * w x z)
    (cap : overlap B (w y) (w x) ≤ 2*n + 24*D*M^2*joint H T y x) :
    P.avg (fun z => occupation H (insert x T) n D J M a
      (Function.update f x z) (updateRows P H G w x z) y) ≤ occupation H T n D J M a f w y := by
  have pay := credit_more host hx H y M
  simp only [occupation,image_more hx,updateRows]
  by_cases e : H.Adj x y
  · simp only [if_pos e,deg_more hx e]
    have sq := bw.square q.single.m
    apply Law.charge host q bw point cap pay
      (fun z _ => h.change_le host q sq sub z) (cost_nonneg host q.single)
      (h.exponential host q sq sub)
    · intro z hz
      have safe := h.safe host q.single
      have p := (bw z hz).1
      rw [Law.row,if_neg (show ¬ G.Adj z z from fun s => s.ne rfl)]
      exact (safe.gain hz p).2.trans
        (mul_le_mul_of_nonneg_right (show 1+2*P.hit G z ≤ 2 by linarith [safe z hz]) p)
    · intro z _
      simp [Law.change]
  simp only [if_neg e,deg_same e]
  apply Law.charge (f := fun _ => 0) (b := 0) host q bw point cap pay
    (by simp) le_rfl (by simp)
  · intro z hz
    linarith only [(bw z hz).1]
  · simp

#print axioms image_more
#print axioms Law.Light.occupation_le
end Bounds567.Packing
