import ErdosGraph3.CubeHostJoint

/-!
# Paying for the off-diagonal blocks

A weak fibre without a witness in the opposite fibre
loses at least one full edge from the target. That pays
its own debit, and two such endpoints save two edges. Otherwise witnesses reimburse the
debits and the exceptional bonuses cover the excess.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

lemma debit_le (G : SimpleGraph V) (f : V → U)
    (R : U → U → Prop) (i j : U) : debit G f R i j ≤ 1 := by
  unfold debit mark
  split_ifs <;> decide

lemma refund (R : U → U → Prop) (h : Weak G f i → j ∈ witnesses G f i) :
    debit G f R i j + bonus G f i j ≤ credit G f i j := by
  by_cases w : Weak G f i
  · rw [credit,if_pos w,if_pos (h w)]
    exact Nat.add_le_add_right (debit_le ..) _
  have e : ¬(Heavy G f i j ∧ Single G f i j) := by
    intro a
    exact w ⟨⟨j,a.1⟩,a.2.small⟩
  simp [bonus,e,credit,debit,w]

lemma Weak.selected (w : Weak G f i) (H : Supported G f S R) : i ∈ S := by
  by_contra h
  have e := w.first
  simp [H.size,flag,h] at e

lemma saved (H : Supported G f S R) (w : Weak G f i) (h : j ∉ witnesses G f i) :
    block G f i j + flag S i * flag S j + 1 ≤ 4 + 2*flag S i + 2*flag S j := by
  have a := no_witness w.first h
  rw [H.size] at a
  by_cases t : j ∈ S <;> simp only [flag,if_pos (w.selected H),t,if_true,if_false] at * <;> omega

lemma allowance (H : Supported G f S R) (no : ¬Q3 ⊑ G) (ij : i ≠ j) :
    block G f i j + flag S i * flag S j ≤
      4 + 2*flag S i + 2*flag S j + bonus G f i j + bonus G f j i := by
  have e : block G f i j ≤ (2+flag S i)*(2+flag S j) := by
    rw [← H.size,← H.size]
    exact arc_le ..
  by_cases a : i ∈ S
  · by_cases b : j ∈ S
    · have h : 8 ≤ block G f i j → 2 ≤ bonus G f i j + bonus G f j i :=
        fun u => Heavy.cover ⟨ij,H.triple a,H.triple b,u⟩ no
      simp only [flag,if_pos a,if_pos b] at e ⊢
      omega
    simp only [flag,if_pos a,if_neg b] at e ⊢
    omega
  by_cases b : j ∈ S <;> simp [flag,a,b] at e ⊢ <;> omega

lemma off (H : Supported G f S R) (no : ¬Q3 ⊑ G) (ij : i ≠ j) :
    block G f i j + flag S i * flag S j + debit G f R i j + debit G f R j i ≤
      4 + 2*flag S i + 2*flag S j + credit G f i j + credit G f j i := by
  have t := debit_le G f R i j
  have u := debit_le G f R j i
  by_cases a : Weak G f i → j ∈ witnesses G f i
  · by_cases b : Weak G f j → i ∈ witnesses G f j
    · have p := refund R a
      have q := refund R b
      have v := allowance H no ij
      omega
    push Not at b
    have p := refund R a
    have g := saved H b.1 b.2
    rw [swap_block,mul_comm (flag S j)] at g
    omega
  push Not at a
  by_cases b : Weak G f j → i ∈ witnesses G f j
  · have q := refund R b
    have g := saved H a.1 a.2
    omega
  push Not at b
  have g := both no ij a.1 b.1 a.2 b.2
  simp only [flag,if_pos (a.1.selected H),if_pos (b.1.selected H)]
  omega

#print axioms refund
#print axioms saved
#print axioms allowance
#print axioms off
end Bounds576.Host
