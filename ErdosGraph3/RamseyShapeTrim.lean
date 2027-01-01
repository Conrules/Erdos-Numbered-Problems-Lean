import ErdosGraph3.RamseyShapeTree

/-!
# Trimming a binary tree while retaining a prescribed defect

If the gap between leaf count and caterpillar size is at least d,
it can be kept at least d at every smaller size down to 2d+2.
This reduces tests on arbitrarily large sets to finite tree tests.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

lemma trim (a : 0 < m) (b : m ≤ mass t) :
    ∃ u, Minor u t ∧ mass u = m := by
  induction t generalizing m with
  | tip => exact ⟨_,.refl _,by rw [mass] at b ⊢; omega⟩
  | join p q l h =>
    by_cases y : m ≤ mass p
    · obtain ⟨u,i,j⟩ := l a y
      exact ⟨_,.left i,j⟩
    rw [mass] at b
    obtain ⟨u,i,j⟩ := h (by omega : 0 < m-mass p) (by omega)
    exact ⟨_,.both (.refl _) i,by rw [mass,j]; omega⟩

lemma gap_join : gap (join p q) =
    min (gap p + mass q) (gap q + mass p) - 1 := by
  have := bounds p
  have := bounds q
  unfold gap
  rw [mass,span]
  omega

lemma Minor.grow (a : Minor u t) : gap u ≤ gap t := by
  induction a with
  | refl => exact le_rfl
  | trans _ _ g h => exact g.trans h
  | @left _ p q _ h =>
    have := positive q
    have : gap p < mass p := by unfold gap; have := bounds p; omega
    rw [gap_join]; omega
  | @right _ p q _ h =>
    have := positive p
    have : gap q < mass q := by unfold gap; have := bounds q; omega
    rw [gap_join]; omega
  | both i j g h =>
    have := i.le
    have := j.le
    rw [gap_join,gap_join]
    omega

theorem trim_gap (a : 2*k+2 ≤ m) (b : m ≤ mass t) (g : k ≤ gap t) :
    ∃ u, Minor u t ∧ mass u = m ∧ k ≤ gap u := by
  induction t generalizing m k with
  | tip => rw [mass] at b; omega
  | join p q l h =>
    by_cases y : m = mass (join p q)
    · exact ⟨_,.refl _,y.symm,g⟩
    rw [mass] at y b
    rw [gap_join] at g
    have := positive p
    have := positive q
    by_cases i : mass p ≤ k
    · by_cases v : mass p = 1
      · obtain ⟨u,w,z,f⟩ := h a (by omega) (by omega)
        exact ⟨_,.right w,z,f⟩
      obtain ⟨u,w,z,f⟩ := h (show 2*(k+1-mass p)+2 ≤ m-mass p by omega)
        (by omega) (by omega)
      exact ⟨_,.both (.refl p) w,by rw [mass,z]; omega,by rw [gap_join,z]; omega⟩
    by_cases j : mass q ≤ k
    · by_cases v : mass q = 1
      · obtain ⟨u,w,z,f⟩ := l a (by omega) (by omega)
        exact ⟨_,.left w,z,f⟩
      obtain ⟨u,w,z,f⟩ := l (show 2*(k+1-mass q)+2 ≤ m-mass q by omega)
        (by omega) (by omega)
      exact ⟨_,.both w (.refl q),by rw [mass,z]; omega,by rw [gap_join,z]; omega⟩
    let d := min (mass p) (m-k-1)
    obtain ⟨u,w,z⟩ := trim (show 0 < d by unfold d; omega) (min_le_left _ _)
    obtain ⟨v,f,r⟩ := trim (show 0 < m-d by unfold d; omega)
      (show m-d ≤ mass q by unfold d; omega)
    refine ⟨_,.both w f,?_,?_⟩
    · rw [mass,z,r]
      unfold d; omega
    rw [gap_join,z,r]
    unfold d; omega

#print axioms trim
#print axioms Minor.grow
#print axioms trim_gap
end Bounds562.Step
