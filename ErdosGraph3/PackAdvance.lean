import ErdosGraph3.PackState

/-!
# Advancing the rows through one placement

A deferred vertex is charged for a new constraint exactly when it is
adjacent to the vertex just placed. All other rows keep their old weight.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y : W} {f : W → V} {w : W → V → ℝ}

def updateRows (P : Law B) (H : SimpleGraph W) (G : SimpleGraph V)
    (w : W → V → ℝ) (x : W) (z : V) (y : W) : V → ℝ :=
  if H.Adj x y then P.row G (w y) z else w y

lemma deg_more (hx : x ∉ T) (e : H.Adj x y) :
    deg H (insert x T) y = deg H T y + 1 := by
  have r : near H (insert x T) y = insert x (near H T y) := by
    ext u
    by_cases p : u = x
    · simp [p,e.symm]
    · simp [p]
  unfold deg
  rw [r,card_insert_of_notMem (by simp [hx])]

lemma deg_same (ne : ¬ H.Adj x y) (T : Finset W) :
    deg H (insert x T) y = deg H T y := by
  have r : near H (insert x T) y = near H T y := by
    ext u
    by_cases p : u = x
    · simp [p,show ¬ H.Adj y x from fun e => ne e.symm]
    · simp [p]
  rw [deg,deg,r]

lemma Live.advance (l : Live H G B n D T f y (w y)) (hx : x ∉ T)
    (light : P.Light G n D M) (safe : P.Safe G) (z : V) :
    Live H G B n D (insert x T) (Function.update f x z) y (updateRows P H G w x z y) := by
  constructor
  · intro u hu
    unfold updateRows
    split
    next e =>
      obtain ⟨p,b⟩ := l.range u hu
      obtain ⟨p',b'⟩ := light.row_bound safe hu p z
      refine ⟨p',b'.trans ?_⟩
      rw [deg_more hx e,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm,Real.exp_add]
      exact mul_le_mul_of_nonneg_left b (exp_pos _).le
    next e =>
      rw [deg_same e]
      exact l.range u hu
  · intro u hu pos v hv a
    unfold updateRows at pos
    rcases mem_insert.mp hv with rfl | sv
    · rw [Function.update_self]
      intro g
      simp [a,Law.row,g] at pos
    · rw [Function.update_of_ne (show v ≠ x from fun h => hx (h ▸ sv))]
      apply l.valid u hu _ v sv a
      split at pos
      · unfold Law.row at pos
        split at pos
        · exact (lt_irrefl _ pos).elim
        · simpa using (lt_div_iff₀ (safe.pos hu)).mp pos
      · exact pos

lemma later_price (s : State H G B n D J M a t T R f w) (host : Host G B n D J)
    (q : Room n D J M a d t) (hx : x ∉ T) (hy : y ∈ R) (lo : deg H T y ≤ d)
    (light : P.Light G n D M) :
    P.avg (fun z => price G B n D J M a (deg H (insert x T) y) (updateRows P H G w x z y)) ≤
      price G B n D J M a (deg H T y) (w y) := by
  by_cases e : H.Adj x y
  · simp only [updateRows,if_pos e,deg_more hx e]
    exact light.price_le host q (s.bound host q hy lo) (s.bal host q hy lo) _
  simp only [updateRows,if_neg e,deg_same e,P.constant,le_refl]

#print axioms Live.advance
#print axioms later_price
end Bounds567.Packing
