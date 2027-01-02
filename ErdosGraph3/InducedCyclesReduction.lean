import ErdosGraph3.InducedCyclesLong

/-!
# Reduction to finite weighted edge systems

An excess of r+1 forces a family of minimum degree two
with exactly r more edges than vertices. Every even subfamily
has weight zero or at least 2k. This also settles the first range.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Bounds544.Shearer (deg)
open RamseyGaps.Trace (near mem_near)

lemma single (g : Shape G A B k) : Remote G A B 1 := by
  intro X i e h c
  obtain ⟨x,j⟩ := e
  have b : X = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr j)
    (by simpa using h)).symm
  have l := c _ j
  rw [apart _ (g.disj.mono_right i),b] at l
  have a : deg G {x} x = 0 := by simp [deg,near]
  have := g.thin x (i j)
  omega

theorem reduce (g : Avoids G S k) (p : 3000 ≤ k) (h : #S ≤ 3*k)
    (e : target (#S) k + 1 + r ≤ #(edges G S)) :
    ∃ z : V, ∃ F, Pairs F ∧ Tight F r ∧ Long z F k ∧
      weight z F ≤ 2*(#S-(k+1)+r) := by
  obtain ⟨A,B,u,w,_⟩ := structure_bound g h p (by omega)
  subst S
  obtain ⟨z,j⟩ := card_pos.mp (show 0 < #A by rw [w.size]; omega)
  have b : z ∉ B := Finset.disjoint_left.mp w.disj j
  have a := (single w).count le_rfl w.disj b
  let E := edges (contract G A z) (insert z B)
  have l : #B+1+r ≤ #E := by
    have t := capacity G A
    unfold target at e
    rw [card_union_of_disjoint w.disj,w.size] at e
    rw [w.size] at t
    unfold E
    omega
  have d := graph_nodes (contract G A z) (insert z B)
  have q := Pairs.graph (contract G A z) (insert z B)
  have v : Dense E r := ⟨card_pos.mp (by omega),
    Nat.le_trans (Nat.add_le_add_right ((card_le_card d).trans (card_insert_le z B)) r) l⟩
  obtain ⟨F,i,c⟩ := select_tight q v
  refine ⟨z,F,q.sub i,c,(long_contracted w z).sub i,?_⟩
  rw [card_union_of_disjoint w.disj,w.size,Nat.add_sub_cancel_left]
  exact c.cap ((nodes_sub i).trans d)

theorem first (g : Avoids G S k) (p : 3000 ≤ k) (h : #S ≤ 2*k) :
    #(edges G S) ≤ target (#S) k := by
  by_contra! l
  obtain ⟨z,F,d,t,f,b⟩ := reduce (r:=0) g p (by omega) (by omega)
  have := f (Subset.refl _) t.active (t.circuit d).euler
  omega

#print axioms reduce
#print axioms first
end Bounds614.Cycles
