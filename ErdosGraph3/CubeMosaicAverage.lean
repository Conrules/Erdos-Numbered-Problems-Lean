import ErdosGraph3.CubeMosaicDecomposition

/-!
# A single block has the uniform distribution

Every inside toggle can be lifted without changing any other
component. Two suitable outside toggles visit the reversing
label exactly once among their four combinations.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Mosaic

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {m : Fin 4 → ℕ} {n : ℕ} {e : Layout n m} {f : Parts m}
  {a c : Fin 4} {x : Finset (Fin n)} {b u v : ℝ}

def weight (e : Layout n m) (a : Fin 4) (y : Finset (Fin (m a))) :=
  (uniform _).E fun x => ind (word e a x = y)

theorem weight_eq (e : Layout n m) (a : Fin 4) (y : Finset (Fin (m a))) :
    weight e a y = weight e a ∅ := by
  induction y using Finset.induction_on with
  | empty => rfl
  | @insert i y z ih =>
    rw [← ih,weight,weight,← mean_toggle (e.symm ⟨a,i⟩) (fun x => ind (word e a x = insert i y))]
    refine (uniform _).congr fun x => ?_
    rw [inside,← show toggle i y = insert i y from if_neg z,
      (Function.Involutive.injective (toggle_twice i)).eq_iff]

theorem word_sum (e : Layout n m) (a : Fin 4) (g : Finset (Fin (m a)) → ℝ) :
    (uniform _).E (fun x => g (word e a x)) = weight e a ∅ * ∑ y, g y := by
  have t (x : Finset (Fin n)) : g (word e a x) =
      ∑ y, g y * ind (word e a x = y) := by simp [ind]
  simp_rw [t]
  rw [mean_sum univ (fun y x => g y * ind (word e a x = y)),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [(uniform _).left,mul_comm,← weight_eq e a y]
  rfl

theorem mean_word (e : Layout n m) (a : Fin 4) (g : Finset (Fin (m a)) → ℝ) :
    (uniform _).E (fun x => g (word e a x)) = (uniform _).E g := by
  have h := word_sum e a (fun _ => 1)
  rw [(uniform _).const,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have u : weight e a ∅ = (Fintype.card (Finset (Fin (m a))) : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_left h.symm
  rw [word_sum,u,mul_sum]
  rfl

theorem one_of_four : ∀ (x : State) (a : Fin 4),
    oneBit x a + oneBit (x+Dense.step (a+1)) a + oneBit (x+Dense.step (a+2)) a +
    oneBit (x+Dense.step (a+1)+Dense.step (a+2)) a = 1 := by decide +kernel

theorem avg_four (i j : Fin n) (F : Finset (Fin n) → ℝ) :
    (uniform _).E (fun x => F x + F (toggle i x) + F (toggle j x) +
      F (toggle j (toggle i x))) = 4 * (uniform _).E F := by
  rw [(uniform _).add,(uniform _).add,(uniform _).add,
    mean_toggle i (fun x => F (toggle j x)),mean_toggle i F,mean_toggle j F]
  ring

end Mosaic

#print axioms Mosaic.mean_word
#print axioms Mosaic.one_of_four
#print axioms Mosaic.avg_four
end Bounds86
