import ErdosGraph3.CubeScaleCoefficient

/-!
# The two colors at a vertex

Use a signed degree and count ordered pairs of directions
making a complete square in each color. Coincident directions
are included. All three local quantities will be constant in
the examples.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Chroma

open Bounds86.Shape Bounds86.Dense

variable {n m : ℕ} {f g : Rules (Fin n)} {i j : Fin n} {x : Finset (Fin n)}
  {b u v : ℝ}

def other (f : Rules (Fin n)) : Rules (Fin n) := fun i x => 1 - f i x

def height (f : Rules (Fin n)) (x : Finset (Fin n)) :=
  ∑ i, sign (f i x)

def tally (f : Rules (Fin n)) (x : Finset (Fin n)) :=
  ∑ i, ∑ j, ind (both f i j x)

structure Regular (f : Rules (Fin n)) (b u v : ℝ) : Prop where
  blind : Blind univ f
  signed : ∀ x, height f x = b
  ones : ∀ x, tally f x = u
  zeros : ∀ x, tally (other f) x = v

theorem other_blind (h : Blind univ f) : Blind univ (other f) := by
  intro i e x
  rw [other,other,h i e]

@[simp] theorem other_one : other f i x = 1 ↔ f i x ≠ 1 := by
  exact (show ∀ t : ZMod 2, 1 - t = 1 ↔ t ≠ 1 by decide) _

@[simp] theorem twice (f : Rules (Fin n)) : other (other f) = f := by
  funext i x
  simp [other]

theorem sign_other (z : ZMod 2) : sign (1-z) = -sign z := by
  have h : 1-z = 1 ↔ z ≠ 1 := (show ∀ t : ZMod 2, 1 - t = 1 ↔ t ≠ 1 by decide) z
  by_cases e : z = 1 <;> simp [sign,e,h]

theorem height_eq (f : Rules (Fin n)) (x : Finset (Fin n)) :
    height f x = 2*(∑ i, edge f i x) - (n:ℝ) := by
  have e (i) : sign (f i x) = 2*edge f i x - 1 := by
    by_cases h : f i x = 1 <;> norm_num [sign,edge,ind,h]
  simp only [height,e,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,card_univ,
    Fintype.card_fin]

theorem mean_height (f : Rules (Fin n)) :
    (uniform _).E (height f) = 2*mass f - (n:ℝ) := by
  rw [show height f = (fun x => 2*(∑ i, edge f i x) - (n:ℝ)) from funext (height_eq f),
    (uniform _).sub,(uniform _).left,mean_sum univ (edge f),(uniform _).const]
  rfl

theorem mean_tally (f : Rules (Fin n)) : (uniform _).E (tally f) = area f := by
  unfold tally area pairs
  rw [mean_sum univ (fun i x => ∑ j, ind (both f i j x))]
  exact sum_congr rfl fun i _ => mean_sum univ (fun j x => ind (both f i j x))

theorem constant_mean (F : Finset (Fin n) → ℝ) (h : ∀ x, F x = u) : (uniform _).E F = u := by
  rw [show F = fun _ => u from funext h,(uniform _).const]

theorem Regular.counts (r : Regular f b u v) :
    2*mass f = n+b ∧ area f = u ∧ area (other f) = v := by
  have a := constant_mean _ r.signed
  rw [mean_height] at a
  rw [← mean_tally,← mean_tally (other f)]
  exact ⟨by linarith only [a],constant_mean _ r.ones,constant_mean _ r.zeros⟩

theorem Regular.swap (r : Regular f b u v) : Regular (other f) (-b) v u where
  blind := other_blind r.blind
  signed x := by simp only [height,other,sign_other,sum_neg_distrib]; exact congrArg Neg.neg (r.signed x)
  ones := r.zeros
  zeros := by rw [twice]; exact r.ones

end Chroma

#print axioms Chroma.height_eq
#print axioms Chroma.mean_tally
#print axioms Chroma.Regular.counts
#print axioms Chroma.Regular.swap
end Bounds86
