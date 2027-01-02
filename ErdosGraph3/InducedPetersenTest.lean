import ErdosGraph3.InducedPetersenBits

/-!
# All pentagons have length k

Check the 64 possible words, then use the number of paths to
bound the size of every other dense set. A bridge attaches the
subdivision to a clique on k+1 vertices.
-/

noncomputable section
namespace Bounds614.Petersen
open Finset SimpleGraph Real
open scoped Classical

open Subdivision
open Cycles
open Assembly (Witness)

variable {P Q J : Finset (Fin 15)} {A : Finset (Fin 10)} {k n t m : ℕ}


set_option maxRecDepth 3500 in
set_option maxHeartbeats 1000000 in
theorem table : ∀ a b c d r s : Bool,
    let J := paths a b c d r s
    J.Nonempty → 5 ≤ #J ∧ (#J = 5 → ∀ u, ∑ i ∈ J, delta u i = u.val) := by
  decide

theorem pentagon (h : Euler (J.image edge)) (e : J.Nonempty) :
    5 ≤ #J ∧ (#J = 5 → ∀ u, ∑ i ∈ J, delta u i = u.val) := by
  obtain ⟨a,b,c,d,r,s,rfl⟩ := code h
  exact table a b c d r s e

lemma short {p : 60 ≤ k} (h : Ends (net k p) A P) (e : P.Nonempty)
    (b : #A ≤ #P) (w : #P ≤ 5) :
    #P = #A ∧ #P = 5 ∧ total (net k p) P = k := by
  have u : ∀ j ∈ P, edge j ⊆ A :=
    fun j i => insert_subset (h j i).1 (singleton_subset_iff.mpr (h j i).2)
  obtain ⟨J,i,v,a,l⟩ := Twelve.select distinct (fun j => card_pair (proper j)) u e b
  obtain ⟨q,y⟩ := pentagon l v
  have t := eq_of_subset_of_card_le i (by omega)
  subst J
  refine ⟨by omega,by omega,?_⟩
  rw [length,y (by omega),show #P = 5 by omega]
  exact Nat.div_add_mod k 5

theorem safe (p : 60 ≤ k) : Safe (net k p) k := by
  intro A P h e b t u
  by_cases v : #P ≤ 5
  · obtain ⟨r,_,l⟩ := short h e b v
    omega
  have m := many_paths (net k p) (by omega : 6 ≤ #P)
    (d:=k/5) (fun x _ => Nat.le_add_right _ _) u
  have := enough_ends h e
  omega

theorem petersen_witness (p : 60 ≤ k) (l : 4*k ≤ n+4) :
    Witness k n (target n k + 6) := by
  refine build (net k p) (safe p) 0 (by decide) ?_
  rw [length_all,Fintype.card_fin,Fintype.card_fin]
  omega

#print axioms table
#print axioms pentagon
#print axioms short
#print axioms safe
#print axioms petersen_witness
end Bounds614.Petersen
