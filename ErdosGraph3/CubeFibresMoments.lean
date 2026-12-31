import ErdosGraph3.CubeFibresCount

/-!
# Two incidence moments of a selection

We now ask how few related pairs the selected set can
contain. First express the second moment of the number
of selected neighbours by the numbers of shared base
neighbours. These counts include possible loops.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U W : Type*} [Fintype U] {R : U → U → Prop} {S : Finset U}
  {π : U → W} {q d : ℕ} {x y : U}

def mass (R : U → U → Prop) (S : Finset U) (x : U) := ∑ y ∈ S, mark R y x

def insideSum (R : U → U → Prop) (S : Finset U) := ∑ x ∈ S, mass R S x

def overlap (R : U → U → Prop) (x y : U) := ∑ z, mark R x z * mark R y z

lemma sum_mass (reg : ∀ x, count R x = d) (S : Finset U) :
    ∑ x, mass R S x = #S*d := by
  unfold mass
  rw [sum_comm]
  exact sum_const_nat (fun x _ => reg x)

omit [Fintype U] in
lemma inside_sum (R : U → U → Prop) (S : Finset U) :
    insideSum R S = ∑ i : S, ∑ j : S, mark R i.val j.val := by
  unfold insideSum mass
  rw [sum_comm,← sum_attach S (fun x => ∑ y ∈ S, mark R x y)]
  exact sum_congr rfl fun i _ => (sum_attach S (mark R i.val)).symm

lemma mass_square (R : U → U → Prop) (S : Finset U) :
    ∑ z, (mass R S z)^2 = ∑ x ∈ S, ∑ y ∈ S, overlap R x y := by
  simp only [mass,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => mul_comm _ _

lemma overlap_card (R : U → U → Prop) (x y : U) :
    overlap R x y = #(univ.filter (fun z => R x z ∧ R y z)) := by
  rw [overlap,card_filter]
  exact sum_congr rfl fun z _ => by
    by_cases u : R x z <;> by_cases v : R y z <;> simp [mark,u,v]

lemma overlap_self (R : U → U → Prop) (x : U) : overlap R x x = count R x := by
  unfold overlap count
  exact sum_congr rfl fun z _ => by by_cases h : R x z <;> simp [mark,h]

lemma overlap_one (h : Thin R) (xy : x ≠ y) : overlap R x y ≤ 1 := by
  rw [overlap_card]
  apply card_le_one.mpr
  intro a u b v
  obtain ⟨l,p⟩ := (mem_filter.mp u).2
  obtain ⟨r,t⟩ := (mem_filter.mp v).2
  exact (h l p r t).resolve_left xy

#print axioms sum_mass
#print axioms inside_sum
#print axioms mass_square
#print axioms overlap_one
end Bounds576
