import ErdosGraph3.StarCopiesMask

/-!
# Independent copies of selected leaf blocks

A mask may see the entire pair of input tuples. Only the two
selected sublists contribute to the product. The selection
sets may overlap and the two draws are always independent.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Finset I}
  {S : I → Law X} {F : I → X → V → ℝ}

def block (F : I → X → V → ℝ) (E : Finset I) (x : I → X) (v : V) :=
  ∏ i ∈ E, F i (x i) v

def gate (μ : Law V) (F : I → X → V → ℝ) (E : Finset I) (b : ℝ) (x : I → X) :=
  ∀ i ∈ E, 1-b ≤ z μ (F i) (x i)

structure Suite (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ)
    (n : ℕ) (L b H : ℝ) : Prop where
  size : Fintype.card I = n
  logcap : 0 ≤ L
  cap : ∀ i x v, 0 ≤ F i x v ∧ F i x v ≤ exp L
  tests : ∀ E D : Finset I, E.card+D.card ≤ n+1 →
    Mask μ ((productLaw S).prod (productLaw S)) (join (block F E) (block F D)) b H

lemma Suite.values (t : Suite μ S F n L b H) (E : Finset I) (x : I → X) (w : V) :
    0 ≤ block F E x w ∧ block F E x w ≤ exp (n*L) := by
  refine ⟨prod_nonneg (fun i _ => (t.cap i (x i) w).1),?_⟩
  refine le_trans (b := ∏ _i ∈ E, exp L) (prod_le_prod
    (fun i _ => (t.cap i (x i) w).1) (fun i _ => (t.cap i (x i) w).2)) ?_
  rw [prod_const,←exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_univ E).trans t.size.le)) t.logcap)

lemma Suite.lower (t : Suite μ S F n L b H) (E : Finset I) (x : I → X) :
    0 ≤ z μ (block F E) x := mean_nonneg μ (fun w => (t.values E x w).1)

theorem Suite.bound (t : Suite μ S F n L b H) (u : 0 < b)
    (j : E.card+D.card ≤ n+1) :
    Bound μ (productLaw S) (productLaw S) (block F E) (block F D) b (top n L) (tail H b) := by
  refine ⟨?_,(t.tests E D j).upper u⟩
  rintro ⟨x,y⟩
  apply mean_le
  intro w
  rw [top,show 2*n*L = n*L+n*L by ring,exp_add]
  exact mul_le_mul (t.values E x w).2 (t.values D y w).2
    (t.values D y w).1 (exp_pos _).le

theorem Suite.upper (t : Suite μ S F n L b H) (u : 0 < b) (E : Finset I) :
    pr (productLaw S) (high μ (block F E) b) ≤ tail H b := by
  have h := (t.bound u (E := E) (D := ∅) (by
    have := (card_le_univ E).trans t.size.le
    simp; omega)).tail
  rw [event,split] at h
  have r : ∀ x y, join (block F E) (block F ∅) (x,y) = block F E x := by
    intro x y
    funext w
    simp [join,block]
  simp only [high,z,r,mean_const] at h
  rw [event]
  exact h

#print axioms Suite.bound
#print axioms Suite.upper
end Bounds562.Star.Copies
