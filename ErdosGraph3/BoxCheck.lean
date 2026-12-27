import ErdosGraph3.BoxRule

/-!
# A finite checker for expansion certificates

A row records the claimed cost and one choice (t,r,a).
Only sides of parameter m with 2m < n need a row.
The base region is handled by the elementary two-output step.
-/

namespace Bounds609.Box
open Finset
variable {m n : ℕ}

theorem endgame (hn : 0 < n) (hle : n ≤ 2*m) : Lift n m (n-m+1) := by
  induction h : n-m generalizing m with
  | zero => exact leaf hn (by omega)
  | succ k ih =>
    have e := ih (m := m+1) (by omega) (by omega)
    exact Box.split e (leaf hn hle)

def allBefore (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => allBefore p i && p i

theorem before {p : ℕ → Bool} (h : allBefore p n = true) (i : ℕ) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBefore,Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (show i ≤ n by omega) with he|rfl
    · exact ih h.1 he
    · exact h.2

def total (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total w i + w i

theorem total_eq (w : ℕ → ℕ) (u : ℕ) : total w u = ∑ j : Fin u, w j.val := by
  induction u with
  | zero => simp [total]
  | succ u ih =>
    rw [total,ih,Fin.sum_univ_castSucc]
    rfl

structure Choice where
  cost : ℕ
  t : ℕ
  r : ℕ
  a : ℕ

abbrev Plan := ℕ → Choice

def width (n : ℕ) (P : Plan) (m : ℕ) :=
  if n ≤ 2*m then n-m+1 else (P m).cost

def side (m t r a i : ℕ) :=
  (max 1 ((2*(a:ℤ)*m + a - t - 1 - 3*((r:ℤ)-1-i)) / ((a:ℤ)-1))).toNat

def test (w : ℕ → ℕ) (m t r a : ℕ) : Bool :=
  decide (1 ≤ t ∧ 2 ≤ a ∧ t ≤ a ∧ (2 ≤ r → 4 ≤ a ∧ t+5 ≤ 2*a ∧ t+10 ≤ 3*a)) &&
  allBefore (fun i => decide (m < side m t r a i)) r &&
  decide (w m = w (m+t) +
    (total (fun j => w (2*m+2*j+r)) t + total (fun i => w (side m t r a i)) r))

theorem step_of_test {w : ℕ → ℕ} {t r a : ℕ} (hm : 0 < m) (h : test w m t r a)
    (ih : ∀ j, m < j → Lift n j (w j)) : Lift n m (w m) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht,ha,hu,hv⟩,he⟩,hz⟩ := h
  rw [hz,total_eq,total_eq]
  have hV : Valid t r a := ⟨ha,hu,hv⟩
  refine rule hV (ih _ (by omega)) _ _ (fun j => ih _ (by omega)) ?_
  intro i
  exact ih (side m t r a i.val) (of_decide_eq_true (before he i.val i.isLt))

def checked (n : ℕ) (P : Plan) : Bool :=
  allBefore (fun i =>
    let m := i+1
    let q := P m
    decide (n ≤ 2*m) || test (width n P) m q.t q.r q.a) (n/2)

theorem certificate {P : Plan} (hn : 0 < n) (hc : checked n P) (hm : 0 < m) :
    Lift n m (width n P m) := by
  induction h : n-m using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases he : n ≤ 2*m
    · rw [width,if_pos he]
      exact endgame hn he
    have htest := before hc (m-1) (by omega)
    dsimp only at htest
    rw [Nat.sub_add_cancel hm,decide_eq_false he,Bool.false_or] at htest
    exact step_of_test hm htest fun j hj => ih (n-j) (by omega) (by omega) rfl

#print axioms certificate
end Bounds609.Box
