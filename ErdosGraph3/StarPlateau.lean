import ErdosGraph3.StarTiny
import ErdosGraph3.StarTwo
import ErdosGraph3.StarExact

/-!
# Consecutive values of both extremal functions

For q = 2^k, k >= 3, put b = q(q-1). The degree forcing a
four-cycle equals q from b through b+3. For q = 4^k, k >= 6,
this extends through b+4. Monotonicity across one step holds
also at the entrance to and exit from these intervals.

For the same q the Ramsey values against stars with
(q-1)^2+r leaves are exactly b+r+1, respectively for
0 <= r <= 2 and 0 <= r <= 3.

The individual ingredients reflect the classical path count,
the finite-field construction, and the results of Yi Yu and
Alcántara cited in StarTwo and StarExact. No eventual
monotonicity statement for all orders is assumed.
-/

noncomputable section
namespace Bounds552
open SimpleGraph Finset
open scoped Classical
variable {q k N r i : ℕ}

theorem path_threshold (pos : 0 < N) (small : N ≤ (q-1)*q) : force4 N ≤ q := by
  apply force4_upper
  intro G thin deg
  let x : Fin N := ⟨0,pos⟩
  have a : G.degree x * (q-1) ≤ #(reach G x) := by
    rw [thin.sum_paths,← card_neighborFinset_eq_degree G x,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y _ => Nat.sub_le_sub_right (deg _) _
  have u := (Nat.mul_le_mul_right (q-1) (deg x)).trans a
  rw [mul_comm] at u
  have e := partition G x
  rw [Fintype.card_fin] at e
  omega

theorem no_tiny (large : 7 ≤ q) (small : r ≤ 1)
    (G : SimpleGraph (Fin ((q-1)*q+r+1))) (thin : Thin G)
    (b : ∀ x, q ≤ G.degree x) : False := by
  have e : q-1+1 = q := by omega
  have sz : Fintype.card (Fin ((q-1)*q+r+1)) = (q-1+1)*(q-1)+1+r := by
    rw [Fintype.card_fin,e,mul_comm]
    omega
  have h := regular thin sz (by omega) (fun x => by rw [e]; exact b x)
  exact h.impossible_tiny (by omega) small

theorem exact_tiny (hk : 3 ≤ k) (hq : q = 2^k) (small : r ≤ 1) :
    ramsey ((q-1)^2+r) = (q-1)*q+r+1 ∧ force4 ((q-1)*q+r+1) = q := by
  have b : 8 ≤ q := hq.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have c : k ≠ 0 := by omega
  have a := no_tiny (by omega : 7 ≤ q) small
  have e : (q-1)*q+r+1 = (q-1)^2+r+q := by
    have : q-1+1 = q := by omega
    nlinarith
  refine ⟨le_antisymm (ramsey_upper e a) (column_ramsey c hq (by omega)),?_⟩
  rw [add_assoc]
  exact le_antisymm (by rw [← add_assoc]; exact force4_upper a)
    (column_threshold c hq (by omega))

theorem exact_offsets (hk : 3 ≤ k) (hq : q = 2^k) (small : r ≤ 2) :
    ramsey ((q-1)^2+r) = (q-1)*q+r+1 ∧ force4 ((q-1)*q+r+1) = q := by
  rcases show r ≤ 1 ∨ r = 2 by omega with a|rfl
  · exact exact_tiny hk hq a
  exact exact_two hk hq

theorem exact_offsets_four (hk : 6 ≤ k) (hq : q = 4^k) (small : r ≤ 3) :
    ramsey ((q-1)^2+r) = (q-1)*q+r+1 ∧ force4 ((q-1)*q+r+1) = q := by
  rcases show r ≤ 2 ∨ r = 3 by omega with a|rfl
  · exact exact_offsets (by omega : 3 ≤ 2*k) (by rw [hq,pow_mul]; norm_num) a
  rw [hq]
  exact powers_four hk

theorem threshold_range (hk : 3 ≤ k) (hq : q = 2^k) (small : i ≤ 3) :
    force4 ((q-1)*q+i) = q := by
  have b : 8 ≤ q := hq.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
  cases i with
  | zero =>
    have p : 0 < q-1 := by omega
    exact le_antisymm (path_threshold (by positivity) (by omega))
      (column_threshold (by omega : k ≠ 0) hq (by omega))
  | succ i => exact (exact_offsets hk hq (by omega : i ≤ 2)).2

theorem threshold_four (hk : 6 ≤ k) (hq : q = 4^k) (small : i ≤ 4) :
    force4 ((q-1)*q+i) = q := by
  rcases show i ≤ 3 ∨ i = 4 by omega with a|rfl
  · exact threshold_range (by omega : 3 ≤ 2*k) (by rw [hq,pow_mul]; norm_num) a
  rw [hq]
  exact (powers_four hk).2

theorem no_drop {b u : ℕ} (hq : q = 2^k) (hk : k ≠ 0) (hb : b = (q-1)*q)
    (hi : 2 ≤ b) (hu : u+1 < q)
    (plateau : ∀ j ≤ u, force4 (b+j) = q)
    (lo : b ≤ N+1) (up : N ≤ b+u) :
    force4 N ≤ force4 (N+1) := by
  have f : force4 N ≤ q := by
    by_cases a : N ≤ b
    · exact path_threshold (by omega) (by omega)
    have h := plateau (N-b) (by omega)
    rw [show b+(N-b) = N by omega] at h
    exact h.le
  apply f.trans
  have e := column_threshold hk hq (by omega : N+1-b < q)
  rwa [← hb,show b+(N+1-b) = N+1 by omega] at e

theorem erdos85_range (hk : 3 ≤ k) (hq : q = 2^k)
    (lo : (q-1)*q ≤ N+1) (up : N ≤ (q-1)*q+3) : force4 N ≤ force4 (N+1) := by
  have p : 8 ≤ q := hq.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
  exact no_drop hq (by omega) rfl (by nlinarith [show 1 ≤ q-1 by omega])
    (by omega : 3+1 < q) (fun _ => threshold_range hk hq) lo up

theorem erdos85_range_four (hk : 6 ≤ k) (hq : q = 4^k)
    (lo : (q-1)*q ≤ N+1) (up : N ≤ (q-1)*q+4) : force4 N ≤ force4 (N+1) := by
  have e : q = 2^(2*k) := by rw [hq,pow_mul]; norm_num
  have p : 8 ≤ q := e.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ 2*k)
  exact no_drop e (by omega) rfl (by nlinarith [show 1 ≤ q-1 by omega])
    (by omega : 4+1 < q) (fun _ => threshold_four hk hq) lo up

#print axioms exact_offsets
#print axioms exact_offsets_four
#print axioms threshold_range
#print axioms threshold_four
#print axioms erdos85_range
#print axioms erdos85_range_four
end Bounds552
