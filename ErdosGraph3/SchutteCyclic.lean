import ErdosGraph3.SchutteLevels
import ErdosGraph3.Cyclic

/-!
# Finite upper certificates for Erdős problem 902

A mask P describes all vertices beating 0 in a cyclic tournament of order N.
The mask B consists of two copies of P. Shifting B gives the vertices beating
any specified target, restricted to the N low bits. A positive test below
is a universal statement about subsets, not a randomized search.
-/

namespace Bounds902
open Finset
open Bounds112 (gap wrap gap_lt allLess less_sound)

def cyclic (N P : ℕ) (x y : Fin N) : Prop :=
  P.testBit (gap N y.val x.val) = true

def skew (N P : ℕ) : Bool :=
  !P.testBit 0 && allLess N (fun i => i == 0 || (P.testBit i != P.testBit (N-i)))

def twice (N P B : ℕ) : Bool :=
  allLess N (fun i => (B.testBit i == P.testBit i) &&
                      (B.testBit (N+i) == P.testBit i))

/-- Start from mask A. Test all k-subsets of [0,q) in decreasing order. -/
def cover (N B : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec
  (fun _ A => A != 0)
  (fun _ step q A => allLess q fun i => step i (A &&& (B >>> (N-i))))

theorem cyclic_tournament {N P : ℕ} (h : skew N P = true) :
    Tournament (cyclic N P) := by
  simp only [skew, Bool.and_eq_true, Bool.not_eq_true'] at h
  have pair : ∀ x y : Fin N, x ≠ y → (cyclic N P x y ↔ ¬cyclic N P y x) := by
    intro x y hxy
    have ne : x.val ≠ y.val := fun e => hxy (Fin.ext e)
    have g : gap N y.val x.val ≠ 0 := by unfold gap; split <;> omega
    have r : N-gap N y.val x.val = gap N x.val y.val := by
      unfold gap
      split_ifs <;> omega
    have eq := less_sound h.2 (gap_lt y.isLt x.isLt)
    simp [g,r] at eq
    unfold cyclic
    cases ha : P.testBit (gap N y.val x.val) <;>
      cases hb : P.testBit (gap N x.val y.val) <;> simp_all
  have ir : ∀ x, ¬cyclic N P x x := by
    intro x
    simp [cyclic,gap,h.1]
  refine ⟨ir, ?_, ?_⟩
  · intro x y hxy
    by_cases e : x = y
    · exact (ir y (e ▸ hxy)).elim
    exact (pair x y e).mp hxy
  · intro x y hxy
    by_cases e : cyclic N P y x
    · exact Or.inr e
    exact Or.inl ((pair x y hxy).mpr e)

theorem shift {N P B i x : ℕ} (hd : twice N P B = true) (hi : i < N) (hx : x < N) :
    (B >>> (N-i)).testBit x = P.testBit (gap N i x) := by
  have he := less_sound hd (gap_lt hi hx)
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  rw [Nat.testBit_shiftRight]
  by_cases h : i ≤ x
  · rw [show N-i+x = N+gap N i x by simp only [gap,if_pos h]; omega]
    exact he.2
  · rw [show N-i+x = gap N i x by simp only [gap,if_neg h]; omega]
    exact he.1

theorem cover_sound {N P B A q k : ℕ}
    (hd : twice N P B = true) (hh : cover N B k q A = true)
    (ha : ∀ x, A.testBit x = true → x < N)
    (s : Finset ℕ) (hc : s.card = k) (hq : ∀ i ∈ s, i < q) (hN : q ≤ N) :
    ∃ x < N, A.testBit x = true ∧ ∀ i ∈ s, P.testBit (gap N i x) = true := by
  induction k generalizing q A s with
  | zero =>
    change (A != 0) = true at hh
    have hp : A ≠ 0 := bne_iff_ne.mp hh
    have bits : ∃ x, A.testBit x = true := by
      by_contra! bad
      apply hp
      exact Nat.eq_of_testBit_eq fun i => by simpa using bad i
    obtain ⟨x,hx⟩ := bits
    exact ⟨x, ha x hx, hx, by simp [card_eq_zero.mp hc]⟩
  | succ k ih =>
    change (allLess q fun i => cover N B k i (A &&& (B >>> (N-i)))) = true at hh
    have sn : s.Nonempty := card_pos.mp (by omega)
    let v := s.max' sn
    have hv := s.max'_mem sn
    have vq : v < q := hq v hv
    have vn := vq.trans_le hN
    have sub : ∀ x, (A &&& (B >>> (N-v))).testBit x = true → x < N := by
      intro x he
      rw [Nat.testBit_and, Bool.and_eq_true] at he
      exact ha x he.1
    have len : (s.erase v).card = k := by
      rw [card_erase_of_mem hv, hc, Nat.add_sub_cancel]
    have sm : ∀ i ∈ s.erase v, i < v := by
      intro i hi
      obtain ⟨ne, hs⟩ := mem_erase.mp hi
      exact lt_of_le_of_ne (s.le_max' i hs) ne
    obtain ⟨x, xn, hb, hg⟩ := ih (less_sound hh vq) sub _ len sm vn.le
    rw [Nat.testBit_and, Bool.and_eq_true, shift hd vn xn] at hb
    refine ⟨x, xn, hb.1, ?_⟩
    intro i hi
    by_cases e : i = v
    · exact e.symm ▸ hb.2
    exact hg i (mem_erase.mpr ⟨e,hi⟩)

theorem cyclic_S {N P B k : ℕ} (hp : P < 2^N) (hs : skew N P = true)
    (hd : twice N P B = true) (hh : cover N B k N P = true) (size : k+1 ≤ N) :
    Admits (k+1) N := by
  classical
  refine ⟨size, cyclic N P, cyclic_tournament hs, ?_⟩
  intro E he
  have hE := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨v, hv⟩ := hE
  let d := fun y : Fin N => gap N v.val y.val
  have inj : Function.Injective d := by
    intro x y eq
    apply Fin.ext
    unfold d gap at eq
    split_ifs at eq <;> omega
  let s := (E.erase v).image d
  have hc : s.card = k := by
    rw [show s = _ from rfl, card_image_of_injective _ inj, card_erase_of_mem hv, he]
    omega
  have ha : ∀ x, P.testBit x = true → x < N := by
    intro x hx
    by_contra! h
    have small := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [Nat.testBit_lt_two_pow small] at hx
    contradiction
  have bound : ∀ i ∈ s, i < N := by
    intro i hi
    obtain ⟨y, _, rfl⟩ := mem_image.mp hi
    exact gap_lt v.isLt y.isLt
  obtain ⟨z,hz,hb,hg⟩ := cover_sound hd hh ha s hc bound le_rfl
  let u : Fin N := ⟨wrap N v.val z, by unfold wrap; split <;> omega⟩
  have wins : ∀ y ∈ E, cyclic N P u y := by
    intro y hy
    unfold cyclic
    by_cases e : y = v
    · subst y
      have heq : gap N v.val u.val = z := by
        change gap N v.val (wrap N v.val z) = z
        unfold gap wrap
        split_ifs <;> omega
      rw [heq]
      exact hb
    have eq : gap N y.val u.val = gap N (d y) z := by
      change gap N y.val (wrap N v.val z) = gap N (gap N v.val y.val) z
      unfold gap wrap
      split_ifs <;> omega
    rw [eq]
    exact hg (d y) (mem_image_of_mem d (mem_erase.mpr ⟨e,hy⟩))
  exact ⟨u, fun hu => (cyclic_tournament hs).irrefl u (wins u hu), wins⟩

end Bounds902
