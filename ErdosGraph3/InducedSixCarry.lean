import ErdosGraph3.InducedSixMove

/-!
# Lengths through a vertex split

Give the new connecting edge length zero. Contracting it in a
dense subfamily keeps the total length and preserves density.
-/

noncomputable section
namespace Bounds614.Six
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

def carry (w : Finset V → ℕ) (x y : V) (e : Finset V) : ℕ :=
  if y ∈ e then if x ∈ e then 0 else w (insert x (e.erase y))
  else w e

lemma old (w : Finset V → ℕ) (x : V) (b : y ∉ nodes H) :
    mass (carry w x y) H = mass w H :=
  sum_congr rfl fun _ i => if_neg (fun t => b (in_nodes i t))

lemma new_spokes (w : Finset V → ℕ) (h : y ∉ insert x U) :
    mass (carry w x y) (spokes y U) = mass w (spokes x (U.erase x)) := by
  have z : x ≠ y := fun e => h (mem_insert.mpr (Or.inl e.symm))
  have r (u) (i : u ∈ U) : carry w x y {y,u} = if u ≠ x then w {x,u} else 0 := by
    have b : y ≠ u := fun e => h (mem_insert.mpr (Or.inr (e.symm ▸ i)))
    by_cases a : u = x
    · subst u; simp [carry]
    simp [carry,b,a,Ne.symm a,z]
  rw [spoke_mass,spoke_mass,sum_congr rfl r,←sum_filter]
  have a : U.filter (· ≠ x) = U.erase x := by ext u; simp [and_comm]
  rw [a]

lemma new_mass (w : Finset V → ℕ) (b : y ∉ nodes H) (q : y ∉ insert x U)
    (d : Disjoint H (spokes x (U.erase x))) :
    mass (carry w x y) (H ∪ spokes y U) = mass w (H ∪ spokes x (U.erase x)) := by
  rw [mass_join _ (apart_spokes _ b),old w _ b,new_spokes w q,mass_join _ d]

lemma contract_dense (d : Disjoint H (spokes x (U.erase x)))
    (b : y ∉ nodes H) (q : y ∉ U) (a : 2 ≤ #U)
    (h : Dense (H ∪ spokes y U) 0) :
    Dense (H ∪ spokes x (U.erase x)) 0 := by
  obtain ⟨i,j⟩ := star_count b q (card_pos.mp (by omega))
  have p : (U.erase x).Nonempty := card_pos.mp (by
    by_cases u : x ∈ U
    · rw [card_erase_of_mem u]; omega
    rw [erase_eq_of_notMem u]; omega)
  have c := card_pos.mpr p
  have t := h.2
  rw [j,i] at t
  have g := card_union_of_disjoint d
  rw [spoke_card] at g
  refine ⟨card_pos.mp (by omega),?_⟩
  rw [nodes_join,spoke_nodes _ p]
  by_cases u : x ∈ U
  · rw [insert_erase u]
    rw [card_erase_of_mem u] at g
    omega
  rw [erase_eq_of_notMem u] at g ⊢
  have v : nodes H ∪ insert x U = insert x (nodes H ∪ U) := by
    ext z; simp only [mem_union,mem_insert]; tauto
  rw [v]
  have := card_insert_le x (nodes H ∪ U)
  omega

#print axioms new_spokes
#print axioms new_mass
#print axioms contract_dense
end Bounds614.Six
