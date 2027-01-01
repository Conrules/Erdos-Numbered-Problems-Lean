import ErdosGraph3.LocalMooreFive

/-!
# Extending a short cycle under an exact-order cap

For the next-to-last parameter in Erdős 667, every p vertices
of the complementary graph span at most p−1 edges. On a set
of minimum degree at least p this implies a forest condition
on all sets of at most p vertices.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

/-- Every nonempty set of at most p vertices of S spans fewer edges
than vertices. Equivalently, no such set contains a cycle. -/
def Sparse (G : SimpleGraph V) (S : Finset V) (p : ℕ) :=
  ∀ ⦃A⦄, A ⊆ S → A.Nonempty → #A ≤ p → #(edges G A) < #A

/-- A lower bound on degrees inside S. -/
def Floor (G : SimpleGraph V) (S : Finset V) (d : ℕ) :=
  ∀ x ∈ S, d ≤ deg G S x

lemma Floor.outside (f : Floor G S p) (i : A ⊆ S) (j : A.Nonempty) (l : #A < p) :
    ∃ y ∈ S, y ∉ A ∧ ∃ x ∈ A, G.Adj y x := by
  obtain ⟨x,a⟩ := j
  have b := f x (i a)
  obtain ⟨y,u,v⟩ := not_subset.mp (show ¬near G S x ⊆ A from
    fun h => l.not_ge (b.trans (card_le_card h)))
  exact ⟨y,(mem_near.mp u).1,v,x,a,(mem_near.mp u).2.symm⟩

lemma increase (a : x ∈ A) (b : y ∉ A) (e : G.Adj y x) :
    #(edges G A)+1 ≤ #(edges G (insert y A)) := by
  have h : 1 ≤ deg G (insert y A) y :=
    card_pos.mpr ⟨x,mem_near.mpr ⟨mem_insert_of_mem a,e⟩⟩
  have u := remove G (mem_insert_self y A)
  rw [erase_insert b] at u
  omega

lemma smaller {A : Finset V} (h : Limit G p (p-1)) (f : Floor G S p) (i : A ⊆ S)
    (j : A.Nonempty) (l : #A ≤ p) : #(edges G A) < #A := by
  by_cases a : #A = p
  · have v := h A a
    have u := card_pos.mpr j
    omega
  obtain ⟨y,u,v,x,b,e⟩ := f.outside i j (by omega)
  have w := increase b v e
  have r := smaller h f (A := insert y A) (insert_subset u i) (insert_nonempty _ _)
    (by rw [card_insert_of_notMem v];omega)
  rw [card_insert_of_notMem v] at r
  omega
termination_by p - #A
decreasing_by rw [card_insert_of_notMem v]; omega

theorem sparse (h : Limit G p (p-1)) (f : Floor G S p) : Sparse G S p :=
  fun _ i j l => smaller h f i j l
#print axioms Floor.outside
#print axioms increase
#print axioms sparse
end Bounds667.Growth
