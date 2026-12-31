import ErdosGraph3.CubeHostLocal

/-!
# A common bound for all ordered blocks

For an off-diagonal pair of related triples we subtract
one from the linear bound. For a related diagonal pair
we subtract two, allowing a full clique even on a triple.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

def cost (R : U → U → Prop) (S : Finset U) (i j : U) : ℕ :=
  if j = i then 2 * mark R i i else flag S i * flag S j * mark R i j

def volume (R : U → U → Prop) (S : Finset U) (i j : U) : ℕ :=
  4 * mark R i j + 2 * (flag S i * mark R i j) + 2 * (flag S j * mark R j i)

def bill (R : U → U → Prop) (S : Finset U) := ∑ i, ∑ j, cost R S i j

lemma price (H : Supported G f S R) (sym : ∀ ⦃i j⦄, R i j → R j i)
    (no : ¬Q3 ⊑ G) (i j : U) :
    block G f i j + cost R S i j + debit G f R i j + debit G f R j i ≤
      volume R S i j + credit G f i j + credit G f j i := by
  by_cases a : R i j
  · by_cases b : j = i
    · subst j
      have t := self_block G f i
      rw [H.size] at t
      by_cases s : i ∈ S <;> simp [debit,volume,cost,flag,s,mark,a] at t ⊢ <;> omega
    simpa [cost,volume,b,mark,a,sym a] using off H no (Ne.symm b)
  have e : ¬ R j i := fun t => a (sym t)
  have z : cost R S i j = 0 := by
    by_cases b : j = i
    · subst j
      simp [cost,mark,a]
    simp [cost,b,mark,a]
  simp [H.empty a,z,debit,mark,a,e]

lemma total_blocks (G : SimpleGraph V) (f : V → U) :
    (∑ i, ∑ j, block G f i j) = 2*G.edgeSet.ncard := by
  have t (g : V → ℕ) : (∑ i, ∑ x ∈ part f i, g x) = ∑ x, g x :=
    sum_fiberwise_of_maps_to (show ∀ x ∈ (univ : Finset V), f x ∈ (univ : Finset U) from
      fun _ _ => mem_univ _) g
  have u (i : U) : (∑ j, block G f i j) = ∑ x ∈ part f i, ∑ y, mark G.Adj x y := by
    simp only [block,arcs,into_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => t (mark G.Adj x)
  simp_rw [u]
  rw [t,incidences]

#print axioms price
#print axioms total_blocks
end Bounds576.Host
