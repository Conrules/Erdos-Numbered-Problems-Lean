import ErdosGraph3.InducedSquaresFind

/-!
# Two disjoint squares

Each vertex of a square has a unique neighbour outside it.
The complement has four edges and must also be a square.
-/

noncomputable section
namespace Bounds614.Squares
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

structure Face (G : SimpleGraph V) (A : Finset V) : Prop where
  card : #A = 4
  regular : ∀ x ∈ A, deg G A x = 2

lemma Face.size (h : Face G A) : #(edges G A) = 4 := by
  have a := sum_congr (s₁:=A) rfl h.regular
  rw [handshake,sum_const,smul_eq_mul,h.card] at a
  omega

lemma cubic_count (h : Cubic G S) : #(edges G S) = 12 := by
  have a := sum_congr (s₁:=S) rfl h.deg3
  rw [handshake,sum_const,smul_eq_mul,h.size] at a
  omega

lemma face (h : Cubic G S) (a : A ⊆ S) (b : #A = 4) (c : 4 ≤ #(edges G A)) :
    Face G A := by
  have v (x) (i : x ∈ A) : deg G A x ≤ 2 := by
    by_contra! k
    have l : near G S x = A.erase x := by
      have q : near G A x ⊆ A.erase x := fun y j =>
        mem_erase.mpr ⟨(mem_near.mp j).2.ne.symm,(mem_near.mp j).1⟩
      have t : near G A x ⊆ near G S x := fun y j =>
        mem_near.mpr ⟨a (mem_near.mp j).1,(mem_near.mp j).2⟩
      change 2 < #(near G A x) at k
      have p : #(near G S x) = 3 := h.deg3 _ (a i)
      rw [←eq_of_subset_of_card_le t (by omega)]
      exact eq_of_subset_of_card_le q (by rw [card_erase_of_mem i,b]; omega)
    have p := Boundary.independent h.free (a i)
    rw [l] at p
    have t := mono G a x
    rw [h.deg3 _ (a i)] at t
    have := Bounds667.remove G i
    omega
  refine ⟨b,(sum_eq_sum_iff_of_le v).mp ?_⟩
  apply le_antisymm (sum_le_sum v)
  rw [handshake,sum_const,smul_eq_mul,b]
  omega

lemma one_across (h : Cubic G (A ∪ B)) (d : Disjoint A B)
    (a : Face G A) (i : x ∈ A) : deg G B x = 1 := by
  have p := h.deg3 x (mem_union_left _ i)
  rw [apart _ d,a.regular _ i] at p
  omega

theorem pair_faces (h : Cubic G S) :
    ∃ A B, S = A ∪ B ∧ Disjoint A B ∧ Face G A ∧ Face G B := by
  obtain ⟨A,v,b,t⟩ := square h
  let B := S \ A
  have u : S = A ∪ B := (union_sdiff_of_subset v).symm
  have d : Disjoint A B := Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i
  have a := face h v b t
  have j : Cubic G (A ∪ B) := by rwa [←u]
  have r := sum_congr (s₁:=A) rfl fun x i => one_across j d a i
  rw [sum_const,smul_eq_mul,b,transpose] at r
  have z := cubic_count j
  rw [across _ d,a.size,r] at z
  refine ⟨A,B,u,d,a,face h sdiff_subset ?_ (by omega)⟩
  rw [card_sdiff_of_subset v,h.size,b]

#print axioms face
#print axioms one_across
#print axioms pair_faces
end Bounds614.Squares
