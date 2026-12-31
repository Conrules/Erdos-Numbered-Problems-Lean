import ErdosGraph3.LopsidedCount
import Mathlib.Tactic.Linarith

/-!
# Induction on the retained event family

The reserve q is a lower bound on the fraction of surviving
colourings whenever one more forbidden event is imposed.
-/

noncomputable section
namespace RamseyGaps.Lopsided
open Finset Real
open scoped Classical

variable {V : Type} {S T U X Y : Finset V} {A B : Event V}
  {F G H : Finset (Event V)} {b d k n r : ℕ} {p q : ℝ}

structure Regular (S : Finset V) (F : Finset (Event V)) (b d : ℕ) : Prop where
  inside : ∀ A ∈ F, A.1 ⊆ S
  size : ∀ A ∈ F, #A.1 = b
  degree : ∀ A ∈ F, ∀ G ⊆ F, #G - #(far G A) ≤ d

def Reserve (q : ℝ) (S : Finset V) (G : Finset (Event V)) : Prop :=
  ∀ ⦃H⦄, H ⊆ G → q^(#G-#H) * mass S H ≤ mass S G

lemma increment (h : Regular S F b d) (i : A ∈ F) (j : G ⊆ F)
    (pq : 0 < q) (l : q ≤ 1) (c : 1 ≤ (1-q)*2^b*q^d) (v : Reserve q S G) :
    q * mass S G ≤ mass S (insert A G) := by
  have g := loss (h.inside A i) G
  rw [h.size A i] at g
  have t : far G A ⊆ G := filter_subset _ _
  have z : q^d * mass S (far G A) ≤ mass S G :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one pq.le l (h.degree A i G j))
      (mass_nn _ _)).trans (v t)
  have u := mul_le_mul_of_nonneg_right c (mass_nn S (far G A))
  have s := mul_le_mul_of_nonneg_left z
    (show 0 ≤ (1-q)*2^b from mul_nonneg (sub_nonneg.mpr l) (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^b)
  linarith only [g,u,s]

theorem reserve (h : Regular S F b d) (pq : 0 < q) (l : q ≤ 1)
    (c : 1 ≤ (1-q)*2^b*q^d) (j : G ⊆ F) : Reserve q S G := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    intro H t
    rcases eq_or_ne G H with e|e
    · simp [e]
    obtain ⟨A,i,u⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨t,e.symm⟩)
    have a := (erase_subset A G).trans j
    have p := ih (G.erase A) (erase_ssubset i) a
    have w := subset_erase.mpr ⟨t,u⟩
    have g := increment h (j i) a pq l c p
    rw [insert_erase i] at g
    rw [show #G - #H = #(G.erase A) - #H + 1 by
      have := card_erase_add_one i
      have := card_le_card w
      omega,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (p w) pq.le).trans g

#print axioms increment
#print axioms reserve
end RamseyGaps.Lopsided
