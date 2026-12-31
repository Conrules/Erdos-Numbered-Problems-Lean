import ErdosGraph3.SkewChoiceSamples
import ErdosGraph3.SkewChoiceRatio

/-!
# Double counting the retained set

At each step choose a t-set leaving plenty of vertices whose
degree into the chosen set is at most w.
-/

noncomputable section
namespace Bounds563.Select
open Finset SimpleGraph Real Bounds563
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

def keep (G : SimpleGraph V) (S T : Finset V) (w : ℕ) :=
  (eligible G S).filter fun x => x ∉ T ∧ #(near G x T) ≤ w

lemma incidence (G : SimpleGraph V) (S : Finset V) (t w : ℕ) :
    (∑ x ∈ eligible G S, #(samples G S t w x)) =
      ∑ T ∈ S.powersetCard t, #(keep G S T w) := by
  simp only [samples,keep,Finset.card_filter]
  exact sum_comm

lemma best (G : SimpleGraph V) (u : t ≤ #S) (p : w ≤ t) :
    ∃ T ∈ S.powersetCard t, #(eligible G S) *
      ((half #S).choose (t-w) * (half #S).choose w) ≤ (#S).choose t * #(keep G S T w) := by
  have f : (S.powersetCard t).Nonempty := card_pos.mp (by
    rw [card_powersetCard];exact Nat.choose_pos u)
  obtain ⟨T,j,l⟩ := exists_max_image (S.powersetCard t) (fun A => #(keep G S A w)) f
  have q := sum_le_sum fun x i => supply (G := G) (S := S) (x := x) i p
  have r := sum_le_sum l
  rw [incidence,sum_const,smul_eq_mul] at q
  rw [sum_const,smul_eq_mul,card_powersetCard] at r
  exact ⟨T,j,q.trans r⟩

theorem retained (h : #S ≤ 2 * #(eligible G S)) (a : 0 < #S)
    (b : 4*t^2 ≤ #S) (p : w ≤ t) :
    ∃ T ∈ S.powersetCard t, #S * t.choose w ≤ 4 * 2^t * #(keep G S T w) := by
  have u : t ≤ #S := by
    have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) t
    omega
  obtain ⟨T,j,l⟩ := best G u p
  refine ⟨T,j,Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos u)⟩
  have z := Nat.mul_le_mul h (ratio a b p)
  linarith only [z,Nat.mul_le_mul_left (4*2^t) l]
#print axioms incidence
#print axioms best
#print axioms retained
end Bounds563.Select
