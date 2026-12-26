import ErdosGraph3.SchutteCover

/-!
# Iterated local lower bounds for problem 902

An additional Boolean records whether a set with an internal predecessor
must exceed the ordinary bound. In that case one fixed internal predecessor
can be removed when counting extensions at the next step.
-/

namespace Bounds902
open Finset

variable {V : Type*} [Fintype V] {G : V → V → Prop}
  {s h j b l : ℕ} {A R : Finset V} {flag : Bool}

def Strong (G : V → V → Prop) (R : Finset V) (j l : ℕ) (flag : Bool) : Prop :=
  Local G R j l ∧
  (flag = true → ∀ U ⊆ R, U.card = j → ∀ y ∈ R, y ∈ preds G U → l < (preds G U).card)

def bonus (cap r : ℕ) (flag : Bool) : ℕ :=
  if flag = true ∧ 0 < r then cap - 1 else 0

theorem Tournament.remove_one (T : Tournament G) [DecidableEq V]
    (hs : A.card = s) (hr : R = preds G A) (next : Level G (s+1) h)
    (pos : 0 < j) (prior : Strong G R (j+1) l flag)
    {U : Finset V} (hu : U ⊆ R) (hj : U.card = j) :
    let r := (preds G U ∩ R).card
    (R.card-j)*l + r + bonus (R.card-h-j) r flag ≤ (preds G U).card*(R.card-h-j) := by
  classical
  let P := preds G U
  let c := R.card-h-j
  have base : ∀ x ∈ R \ U, l ≤ (P.bipartiteBelow G x).card := by
    intro x hx
    obtain ⟨xr,xu⟩ := mem_sdiff.mp hx
    have h' := prior.1 (insert x U) (insert_subset xr hu) (by rw [card_insert_of_notMem xu,hj])
    rw [preds_insert (G := G) U x] at h'
    exact h'
  have plain := T.charge hs hr next hu hj pos (Subset.refl _) base
  change (R.card-j)*l + (P ∩ R).card + bonus c (P ∩ R).card flag ≤ P.card*c
  unfold bonus
  split
  case isFalse => exact (Nat.add_zero _).le.trans plain
  case isTrue hy =>
    obtain ⟨y,hy'⟩ := card_pos.mp hy.2
    obtain ⟨yp,yr⟩ := mem_inter.mp hy'
    have bias : ∀ x ∈ R \ U, l ≤ ((P.erase y).bipartiteBelow G x).card := by
      intro x hx
      have eq : (P.erase y).bipartiteBelow G x = (P.bipartiteBelow G x).erase y := by
        ext z
        simp [and_assoc]
      rw [eq]
      by_cases e : y ∈ P.bipartiteBelow G x
      · obtain ⟨xr,xu⟩ := mem_sdiff.mp hx
        have hh := prior.2 hy.1 (insert x U) (insert_subset xr hu)
          (by rw [card_insert_of_notMem xu,hj]) y yr
        rw [preds_insert (G := G) U x] at hh
        have blk : l < (P.bipartiteBelow G x).card := hh e
        rw [card_erase_of_mem e]
        omega
      · rw [erase_eq_of_notMem e]
        exact base x hx
    have strong := T.charge hs hr next hu hj pos (erase_subset y P) bias
    have ei : P.erase y ∩ R = (P ∩ R).erase y := by ext; simp
    rw [ei,card_erase_of_mem hy',card_erase_of_mem yp] at strong
    have one : 0 < P.card := card_pos.mpr ⟨y,yp⟩
    have plus : (P.card-1)*c+c = P.card*c := by
      rw [← Nat.succ_mul, show (P.card-1).succ = P.card by omega]
    change (R.card-j)*l + ((P ∩ R).card-1) ≤ (P.card-1)*c at strong
    by_cases hc : c = 0
    · rw [hc, Nat.zero_sub, Nat.add_zero, ← hc]
      exact plain
    omega

def ceilDiv (a c : ℕ) : ℕ := (a+c-1)/c

private theorem ceil_le {a c p : ℕ} (he : a ≤ p*c) : ceilDiv a c ≤ p := by
  by_cases hz : c = 0
  · simp [ceilDiv,hz]
  have hc : 0 < c := by omega
  apply Nat.le_of_lt_succ
  rw [ceilDiv, Nat.div_lt_iff_lt_mul hc,Nat.succ_mul]
  omega

/-- A certified local update. The strict comparison uses a unit charge
only when an internal predecessor is present. -/
def liftRow (m h j deg inside : ℕ) (state : ℕ × Bool) : ℕ × Bool :=
  let cap := m-h-j
  let ask := (m-j)*state.1
  let count := max deg (ceilDiv (ask+inside+bonus cap inside state.2) cap)
  (count, decide (count*cap < ask + 1 + bonus cap 1 state.2))

theorem Tournament.liftRow_sound (T : Tournament G)
    (hs : A.card = s) (hr : R = preds G A) (next : Level G (s+1) h)
    (pos : 0 < j) (inside : Level G (s+j) b) {deg : ℕ} (global : Level G j deg)
    {state : ℕ × Bool} (prior : Strong G R (j+1) state.1 state.2) :
    let result := liftRow R.card h j deg b state
    Strong G R j result.1 result.2 := by
  classical
  let c := R.card-h-j
  let ask := (R.card-j)*state.1
  let count := max deg (ceilDiv (ask+b+bonus c b state.2) c)
  constructor
  · intro U hu hj
    have cost := T.remove_one hs hr next pos prior hu hj
    have ub := T.internal hs hr hu hj inside
    change ask + (preds G U ∩ R).card + bonus c (preds G U ∩ R).card state.2 ≤
      (preds G U).card*c at cost
    apply max_le (global _ hj)
    apply ceil_le
    change ask+b+bonus c b state.2 ≤ (preds G U).card*c
    have mono : bonus c b state.2 ≤ bonus c (preds G U ∩ R).card state.2 := by
      unfold bonus
      split
      · next hb =>
          rw [if_pos ⟨hb.1,hb.2.trans_le ub⟩]
      · exact Nat.zero_le _
    exact (Nat.add_le_add (Nat.add_le_add_left ub _) mono).trans cost
  · intro active U hu hj y yr yp
    have cost := T.remove_one hs hr next pos prior hu hj
    have ub : 0 < (preds G U ∩ R).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨yp,yr⟩⟩
    change decide (count*c < ask+1+bonus c 1 state.2) = true at active
    have gt := of_decide_eq_true active
    change ask + (preds G U ∩ R).card + bonus c (preds G U ∩ R).card state.2 ≤
      (preds G U).card*c at cost
    have inc : count*c < (preds G U).card*c := by
      simp only [bonus,ub,Nat.zero_lt_one] at gt cost
      omega
    exact Nat.lt_of_mul_lt_mul_right inc

end Bounds902
