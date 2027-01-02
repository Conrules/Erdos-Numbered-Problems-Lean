import ErdosGraph3.InducedTwelveTable

/-!
# All dense sets of paths in the weighted Wagner graph

A dense set of base cost at most six must coincide with the
circuit selected inside it. Every larger cost leaves room for
the forbidden order to be avoided.
-/

noncomputable section
namespace Bounds614.Twelve
open Finset SimpleGraph Real
open scoped Classical

open Subdivision
open Cycles
open Junction (SafeAt share)
open Assembly (Witness)

variable {P Q J : Finset (Fin 12)} {A : Finset (Fin 8)} {k n t m : ℕ}


def net (k : ℕ) (p : 120 ≤ k) : Network (Fin 8) (Fin 12) where
  src := Squares.src false
  dst := Squares.dst false
  span i := base i * (k/6) + delta (residue k) i
  proper := Squares.proper false
  large i := by
    have := Nat.mul_le_mul_right (k/6) (base_positive i)
    omega

lemma length (p : 120 ≤ k) (P : Finset (Fin 12)) :
    total (net k p) P = (∑ i ∈ P, base i) * (k/6) + ∑ i ∈ P, delta (residue k) i := by
  simp only [total,net,sum_add_distrib,sum_mul]

theorem length_all (p : 120 ≤ k) : total (net k p) univ =
    Squares.toll k + if join (residue k) then 1 else 0 := by
  rw [length,base_sum,offsets,toll_eq,add_assoc]

lemma detect {p : 120 ≤ k} (h : Ends (net k p) A P) (e : P.Nonempty) (b : #A ≤ #P) :
    ∃ J ⊆ P, J.Nonempty ∧ #J ≤ #A ∧ Euler (J.image edge) := by
  refine select (f:=edge) (Squares.ends_inj false) ?_ ?_ e b
  · intro j
    exact card_pair (Squares.proper false j)
  intro j i
  exact insert_subset (h _ i).1 (singleton_subset_iff.mpr (h _ i).2)

lemma short {p : 120 ≤ k} (h : Ends (net k p) A P) (e : P.Nonempty) (b : #A ≤ #P)
    (m : ∑ i ∈ P, base i ≤ 6) :
    #P = #A ∧ (∑ i ∈ P, base i) = 6 ∧ ∀ r, admissible P r := by
  obtain ⟨J,i,u,v,t⟩ := detect h e b
  obtain ⟨w,l⟩ := even_test t u
  have a := sum_le_sum (s:=P \ J) fun j _ => base_positive j
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset i] at a
  have y := sum_sdiff (f:=base) i
  have q := card_le_card i
  have f := eq_of_subset_of_card_le i (by omega)
  subst J
  exact ⟨by omega,by omega,l (by omega)⟩

lemma large (p : 120 ≤ k) (w : 7 ≤ ∑ i ∈ P, base i) :
    k + 2 + #P < total (net k p) P := by
  have c := card_le_univ P
  rw [Fintype.card_fin] at c
  have := Nat.mul_le_mul_right (k/6) w
  rw [length]
  omega

theorem sizes {p : 120 ≤ k} (h : Ends (net k p) A P) (e : P.Nonempty) (b : #A ≤ #P)
    (u : t + #P = #A + total (net k p) P) :
    k ≤ t ∧ t ≠ k+2 ∧ (join (residue k) → mark ∈ P → k < t) := by
  by_cases v : ∑ i ∈ P, base i ≤ 6
  · obtain ⟨c,d,w⟩ := short h e b v
    obtain ⟨y,z,l⟩ := w (residue k)
    have r : (residue k).val = k%6 := rfl
    rw [length,d] at u
    exact ⟨by omega,by omega,fun i j => by have := l i j; omega⟩
  have := large p (by omega : 7 ≤ ∑ i ∈ P, base i)
  exact ⟨by omega,by omega,fun _ _ => by omega⟩

#print axioms length_all
#print axioms detect
#print axioms short
#print axioms large
#print axioms sizes
end Bounds614.Twelve
