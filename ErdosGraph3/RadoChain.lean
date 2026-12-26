import ErdosGraph3.RadoState

/-!
# Checking a table of finite upper bounds for the directed Ramsey problem

At stage p a lower estimate L greater than a(k) is impossible if
k is a previously handled index. Otherwise one deletion gives a
new state with a smaller independence bound. There is no graph search
or unverified base case.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical

def drops (a : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, L, _ => decide (0 < L)
  | k+1, p, L, C =>
    if 0 < p ∧ a (k+1) < L then true else
      decide (2*(k+1)+1 ≤ L ∧ (2*(k+3) ≤ L ∨ p = 0)) &&
        drops a k (p+1) (L + gain p L C - (2*(k+1)+1))
          (C + 2*(a (k+1)-L) + 4*(k+1) + 2*(k+2)*gain p L C)

def Ceiling (k n : ℕ) : Prop :=
  ∀ {V : Type} (G : V → V → Prop) (s : Finset V), Limited G k s → #s ≤ n

variable {a : ℕ → ℕ} {k p L C r : ℕ} {V : Type} {G : V → V → Prop} {s : Finset V}

theorem drops_sound (small : ∀ i < k+p, Ceiling i (a i))
    (h : State G s k p L C) (start : p = 0 → #s = L)
    (pass : drops a k p L C = true) : False := by
  induction k generalizing p L C s with
  | zero =>
    rw [drops,decide_eq_true_eq] at pass
    have b := h.limit.order
    have e := h.lower
    omega
  | succ k ih =>
    rw [drops] at pass
    split at pass
    next z =>
      have low := h.lower
      have top := small (k+1) (by omega) G s h.limit
      omega
    next =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at pass
      have upper : #s - L ≤ a (k+1)-L := by
        by_cases b : p = 0
        · rw [start b,Nat.sub_self]
          exact Nat.zero_le _
        · exact Nat.sub_le_sub_right (small (k+1) (by omega) G s h.limit) L
      obtain ⟨t,nxt⟩ := h.next pass.1.1 (pass.1.2.imp_right start) upper
      exact ih (fun i hi => small i (by omega)) nxt (by omega) pass.2

theorem ceiling_step (prev : ∀ i < k, Ceiling i (a i))
    (pass : drops a k 0 (a k + 1) 0 = true) : Ceiling k (a k) := by
  intro V G s h
  by_contra! lt
  obtain ⟨t,sub,ht⟩ := exists_subset_card_eq (show a k + 1 ≤ #s from lt)
  have b : Limited G k t := ⟨h.free,fun u hu => h.cap u (hu.trans sub)⟩
  have q := b.state
  rw [ht] at q
  exact drops_sound prev q (fun _ => ht) pass

def runTable (a : ℕ → ℕ) : ℕ → Bool
  | 0 => drops a 0 0 (a 0 + 1) 0
  | n+1 => runTable a n && drops a (n+1) 0 (a (n+1)+1) 0

theorem run_sound (h : runTable a r = true) : ∀ k ≤ r, Ceiling k (a k) := by
  induction r with
  | zero =>
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact ceiling_step (by simp) h
  | succ r ih =>
    rw [runTable,Bool.and_eq_true] at h
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl|lt
    · exact ceiling_step (fun i hi => ih h.1 i (Nat.le_of_lt_succ hi)) h.2
    · exact ih h.1 k (Nat.le_of_lt_succ lt)

theorem Ceiling.ramsey {k n : ℕ} (h : Ceiling k n) :
    dirRamsey3 (k+1) ≤ n+1 := by
  apply least_threshold
  intro G
  by_cases yes : Triangle G
  · exact Or.inr yes
  left
  by_contra no
  have b : Limited G k univ := by
    refine ⟨yes,?_⟩
    intro t _ hi
    by_contra! ht
    exact no ⟨t,ht,hi⟩
  have := h G _ b
  simp at this

#print axioms run_sound
#print axioms Ceiling.ramsey
end Bounds112
