import ErdosGraph3.CubeFibresMoments

/-!
# Subtracting pairs in the same coordinate class

Two distinct points in the same class have no common
neighbour. Recording this in the second-moment estimate
gives the entire finite correction in the mixing bound.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U W : Type*} [Fintype U] {R : U → U → Prop} {S : Finset U}
  {π : U → W} {q d : ℕ} {x y : U}

def loadAt (π : U → W) (S : Finset U) (w : W) := #(S.filter (fun x => π x = w))

def Separates (R : U → U → Prop) (π : U → W) : Prop :=
  ∀ ⦃x y z⦄, R x z → R y z → π x = π y → x = y

lemma pair_cost (h : Thin R) (reg : ∀ x, count R x = d) (sep : Separates R π)
    (x y : U) : overlap R x y + (if π y = π x then 1 else 0) ≤
      1 + (if y = x then d else 0) := by
  by_cases e : y = x
  · subst y
    simp [overlap_self,reg,add_comm]
  by_cases f : π y = π x
  · have z : (univ.filter (fun t => R x t ∧ R y t)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t v
      obtain ⟨a,b⟩ := (mem_filter.mp v).2
      exact e (sep b a f)
    rw [overlap_card,z]
    simp [e,f]
  simpa [e,f] using overlap_one h (Ne.symm e)

lemma pair_row (h : Thin R) (reg : ∀ x, count R x = d) (sep : Separates R π) (hx : x ∈ S) :
    (∑ y ∈ S, overlap R x y) + loadAt π S (π x) ≤ #S+d := by
  have w := sum_le_sum (s := S) fun y _ => pair_cost h reg sep x y
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq',if_pos hx] at w
  rwa [loadAt,card_filter]

omit [Fintype U] in
lemma loads_square [Fintype W] (π : U → W) (S : Finset U) :
    ∑ x ∈ S, loadAt π S (π x) = ∑ w, (loadAt π S w)^2 := by
  rw [← sum_fiberwise_of_maps_to (show (S : Set U).MapsTo π (univ : Finset W) from
    fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro w _
  rw [sum_const_nat (m := loadAt π S w) (fun x h => by rw [(mem_filter.mp h).2]),sq]
  rfl

theorem upper_mass [Fintype W] (h : Thin R) (reg : ∀ x, count R x = d)
    (sep : Separates R π) (S : Finset U) :
    (∑ z, (mass R S z)^2) + (∑ w, (loadAt π S w)^2) ≤ #S^2 + #S*d := by
  have e := sum_le_sum (s := S) fun _ hx => pair_row h reg sep hx
  rw [sum_add_distrib,loads_square,← mass_square,sum_const,smul_eq_mul] at e
  linarith only [e]

#print axioms pair_row
#print axioms loads_square
#print axioms upper_mass
end Bounds576
