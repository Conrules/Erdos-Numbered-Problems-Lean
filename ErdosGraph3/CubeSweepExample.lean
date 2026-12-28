import ErdosGraph3.CubeSweepGraph
import ErdosGraph3.CubeRealize

/-!
# Full directions and a parity rule on the others

Every edge in a chosen set of directions is present. In each
remaining direction use even parity of all the other bits.
Only pairs of full directions can support a square.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {n k : ℕ} {A : Finset (Fin n)} {i j : Fin n} {x : Finset (Fin n)}

def striped (A : Finset (Fin n)) : Rules (Fin n) :=
  fun i x => if i ∈ A ∨ (x.erase i).card % 2 = 0 then 1 else 0

theorem striped_blind (A : Finset (Fin n)) : Blind univ (striped A) := by
  intro i _ x
  by_cases a : i ∈ x
  · rw [insert_eq_of_mem a]
  simp [striped,a]

theorem striped_ordered (A : Finset (Fin n)) : SideSymmetric univ (striped A) := by
  intro i _ a _ b _ t x u v
  have l : a ≠ i := by unfold SameSide at t; grind
  have r : b ≠ i := by unfold SameSide at t; grind
  have c : a ∉ x.erase i := by simp [u]
  have d : b ∉ x.erase i := by simp [v]
  rw [striped,striped,erase_insert_of_ne l,erase_insert_of_ne r,
    card_insert_of_notMem c,card_insert_of_notMem d]

theorem striped_add (h : i ∉ A) (ne : j ≠ i) (u : j ∉ x) :
    sign (striped A i (insert j x)) = -sign (striped A i x) := by
  have m : j ∉ x.erase i := by simp [u]
  rw [striped,striped,erase_insert_of_ne ne,card_insert_of_notMem m]
  by_cases t : (x.erase i).card % 2 = 0
  · have z : ((x.erase i).card+1)%2 ≠ 0 := by omega
    simp [h,t,z,sign]
  have z : ((x.erase i).card+1)%2 = 0 := by omega
  simp [h,t,z,sign]

theorem striped_flip (h : i ∉ A) (ne : j ≠ i) (x : Finset (Fin n)) :
    sign (striped A i (toggle j x)) = -sign (striped A i x) := by
  by_cases u : j ∈ x
  · have z := striped_add h ne (notMem_erase j x)
    rw [insert_erase u] at z
    rw [toggle,if_pos u,z,neg_neg]
  rw [toggle,if_neg u,striped_add h ne u]

theorem striped_bias (hn : 2 ≤ n) (A : Finset (Fin n)) (i : Fin n) :
    bias (striped A) i = if i ∈ A then 1 else 0 := by
  by_cases h : i ∈ A
  · simp [bias,striped,h,sign,(uniform _).const]
  have v : 0 < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj⟩ := card_pos.mp v
  have e := (uniform _).congr (striped_flip h (mem_erase.mp hj).1)
  rw [mean_toggle j (fun x => sign (striped A i x))] at e
  have z := (uniform _).left (-1) (fun x => sign (striped A i x))
  simp only [neg_one_mul] at z
  rw [bias,if_neg h]
  linarith only [e,z]

theorem striped_force (ne : j ≠ i) (u : j ∉ x)
    (a : striped A i x = 1) (b : striped A i (insert j x) = 1) : i ∈ A := by
  by_contra h
  have w := striped_add h ne u
  rw [a,b] at w
  norm_num [sign] at w

theorem striped_full (A : Finset (Fin n)) (i j : Fin n) (x : Finset (Fin n)) :
    full (striped A) i j x ↔ i ∈ A ∧ j ∈ A ∧ full (edgeRule (cube n)) i j x := by
  constructor
  · rintro ⟨t,u,v,a,b,c,d⟩
    exact ⟨striped_force t.ne' v a b,striped_force t.ne u c d,
      t,u,v,cube_one _ _,cube_one _ _,cube_one _ _,cube_one _ _⟩
  · rintro ⟨hi,hj,l,u,v,_⟩
    simp [full,l,u,v,striped,hi,hj]

theorem striped_rate (A : Finset (Fin n)) (i j : Fin n) :
    sqRate (striped A) i j = if i ∈ A ∧ j ∈ A then sqRate (edgeRule (cube n)) i j else 0 := by
  by_cases a : i ∈ A <;> by_cases b : j ∈ A <;>
    simp [sqRate,striped_full,a,b,ind,(uniform _).const]

end Sweep

#print axioms Sweep.striped_ordered
#print axioms Sweep.striped_bias
#print axioms Sweep.striped_full
#print axioms Sweep.striped_rate
end Bounds86
