import ErdosGraph3.PlaneRepairBase
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Independent point sampling on a finite set

We use a finite weighted sum throughout. Normalization
follows from the product expansion. The existence argument
does not require all the weights to be positive.
-/

noncomputable section
namespace Bounds1159.Sample
open Finset Filter Real
open scoped Classical

variable {P : Type} [Fintype P] {p t x a b : ℝ}
  {S T U : Finset P} {f g : Finset P → ℝ}

def coin (p : ℝ) (S : Finset P) : ℝ :=
  (∏ _ ∈ S, p) * ∏ _ ∈ Sᶜ, (1-p)

def mean (p : ℝ) (f : Finset P → ℝ) := ∑ S, coin p S * f S

lemma coin_nn (a : 0 ≤ p) (b : p ≤ 1) (S : Finset P) : 0 ≤ coin p S :=
  mul_nonneg (prod_nonneg fun _ _ => a) (prod_nonneg fun _ _ => sub_nonneg.mpr b)

lemma coin_sum (P : Type) [Fintype P] (p : ℝ) : ∑ S : Finset P, coin p S = 1 := by
  unfold coin
  rw [← Fintype.prod_add (fun _ : P => p) (fun _ => 1-p)]
  simp

lemma constant (P : Type) [Fintype P] (p x : ℝ) :
    mean p (fun _ : Finset P => x) = x := by
  rw [mean,← sum_mul,coin_sum,one_mul]

lemma mono (a : 0 ≤ p) (b : p ≤ 1) (e : ∀ S, f S ≤ g S) : mean p f ≤ mean p g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (e S) (coin_nn a b S)

lemma factor (p x : ℝ) (f : Finset P → ℝ) :
    mean p (fun S => x*f S) = x*mean p f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma plus (p : ℝ) (f g : Finset P → ℝ) :
    mean p (fun S => f S + g S) = mean p f + mean p g := by
  simp [mean,mul_add,sum_add_distrib]

lemma series {I : Type} (p : ℝ) (B : Finset I) (f : I → Finset P → ℝ) :
    mean p (fun S => ∑ i ∈ B, f i S) = ∑ i ∈ B, mean p (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

lemma instance_le (u : 0 ≤ p) (v : p ≤ 1) (h : mean p f ≤ x) :
    ∃ S : Finset P, f S ≤ x := by
  by_contra! l
  obtain ⟨S,_,e⟩ : ∃ S ∈ (univ : Finset (Finset P)), 0 < coin p S := by
    by_contra! w
    have z := sum_nonpos w
    rw [coin_sum] at z
    exact one_pos.not_ge z
  have g : mean p (fun _ : Finset P => x) < mean p f := by
    apply sum_lt_sum
    · exact fun T _ => mul_le_mul_of_nonneg_left (l T).le (coin_nn u v _)
    exact ⟨S,mem_univ _,mul_lt_mul_of_pos_left (l S) e⟩
  rw [constant] at g
  exact g.not_ge h
#print axioms coin_sum
#print axioms mono
#print axioms series
#print axioms instance_le
end Bounds1159.Sample
