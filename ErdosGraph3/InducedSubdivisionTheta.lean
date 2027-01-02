import ErdosGraph3.InducedSubdivisionCriterion

/-!
# Networks on two branch vertices

One path has length floor(k/2) and the others have length ceil(k/2).
Two paths use k or k+1 vertices. Three or more paths already use more than k+2.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

def theta (m k : ℕ) (p : 14 ≤ k) : Network (Fin 2) (Fin m) where
  src _ := 0
  dst _ := 1
  span x := if x.val = 0 then k/2 else k-k/2
  proper _ := by decide
  large x := by split <;> omega

lemma theta_total (p : 14 ≤ k) (P : Finset (Fin m)) :
    total (theta m k p) P ∈ ({#P*(k-k/2), (#P-1)*(k-k/2)+k/2} : Finset ℕ) := by
  by_cases q : ∃ e ∈ P, e.val = 0
  · obtain ⟨e,i,b⟩ := q
    have a : ∀ f ∈ P.erase e, (theta m k p).span f = k-k/2 := by
      intro f j
      have h : f.val ≠ 0 := fun u => (mem_erase.mp j).1 (Fin.ext (u.trans b.symm))
      simp [theta,h]
    refine mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))
    rw [total,←sum_erase_add _ _ i,sum_congr rfl a,sum_const,smul_eq_mul,card_erase_of_mem i]
    simp [theta,b]
  refine mem_insert.mpr (Or.inl ?_)
  have a : ∀ f ∈ P, (theta m k p).span f = k-k/2 := by
    intro f j
    have h : f.val ≠ 0 := fun u => q ⟨f,j,u⟩
    simp [theta,h]
  rw [total,sum_congr rfl a,sum_const,smul_eq_mul]

lemma min_total (D : Network B E) (P : Finset E) (q : ∀ e ∈ P, m ≤ D.span e) :
    #P*m ≤ total D P := by
  have a := sum_le_sum q
  rw [sum_const,smul_eq_mul] at a
  exact a

theorem theta_safe (m : ℕ) (p : 14 ≤ k) : Safe (theta m k p) k := by
  intro A P h a b t q
  obtain ⟨e,i⟩ := a
  have j : #A = 2 := by
    have w := h e i
    have v : ({0,1} : Finset (Fin 2)) ⊆ A := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact w
    have h₁ := card_le_card v
    have h₂ := card_le_univ A
    simp at h₁ h₂
    omega
  by_cases y : #P = 2
  · have r := theta_total p P
    rw [mem_insert,mem_singleton,y] at r
    simp only [Nat.reduceSub,one_mul] at r
    omega
  have v := min_total (theta m k p) P (m:=k/2) (by
    intro e _
    change k/2 ≤ if e.val = 0 then k/2 else k-k/2
    split <;> omega)
  have r := Nat.mul_le_mul_right (k/2-1) (by omega : 3 ≤ #P)
  rw [Nat.mul_sub #P _ _,Nat.mul_one] at r
  omega

#print axioms theta_total
#print axioms min_total
#print axioms theta_safe
end Bounds614.Subdivision
