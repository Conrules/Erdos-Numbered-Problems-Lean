import ErdosGraph3.InducedSixExpand

/-!
# Ruling out equal neighbourhoods

Two vertices with the same three neighbours provide a subgraph
with six edges on five vertices. The other eight vertices support
at least nine edges. Each part uses half the required length.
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

open Bounds667.Growth (edge_mono)

lemma rank_two (p : Pairs F) (d : Dense F 1) (l : Lower w F k) : 3*k ≤ mass w F := by
  obtain ⟨J,K,a,b,e,i,j⟩ := rows (r:=0) p d
  have c := a.add b (fun h => j (h ▸ i))
  have t := four_sets w a.sub b.sub (empty_subset _) (fun _ _ _ => notMem_empty _)
  rw [show J ∆ K ∆ ∅ = J ∆ K by ext e; simp [mem_symmDiff]] at t
  have := l a
  have := l b
  have := l c
  omega

lemma separate (p : Pairs F) (l : Lower w F k) (i : H ⊆ F) (j : J ⊆ F)
    (v : Dense H 1) (b : Dense J 1) (u : Disjoint H J) : 6*k ≤ mass w F := by
  have := rank_two (p.sub i) v (l.sub i)
  have := rank_two (p.sub j) b (l.sub j)
  have t := mass_le w (union_subset i j)
  rw [mass_join _ u] at t
  omega

lemma double_star (a : x ∉ T) (b : y ∉ T) (d : x ≠ y) (q : #T = 3) :
    Dense (spokes x T ∪ spokes y T) 1 := by
  have i := card_pos.mp (show 0 < #T by omega)
  have f : Disjoint (spokes x T) (spokes y T) := by
    have h : x ∉ nodes (spokes y T) := by rw [spoke_nodes y i]; simp [a,d]
    exact (apart_spokes T h).symm
  have e := card_union_of_disjoint f
  rw [spoke_card,spoke_card,q] at e
  refine ⟨card_pos.mp (by omega),?_⟩
  rw [nodes_join,spoke_nodes x i,spoke_nodes y i,e]
  have z : insert x T ∪ insert y T = insert x (insert y T) := by
    ext u; simp only [mem_union,mem_insert]; tauto
  rw [z,card_insert_of_notMem (by simp [d,a]),card_insert_of_notMem b,q]

lemma star_edges (i : x ∈ S) : spokes x (near G S x) ⊆ edges G S := by
  intro e j
  obtain ⟨z,v,rfl⟩ := mem_image.mp j
  exact to_pair i (mem_near.mp v).1 (mem_near.mp v).2

lemma no_twins (s : #S = 10) (v : ∀ z ∈ S, deg G S z = 3)
    (l : Lower w (edges G S) k) (m : mass w (edges G S) < 6*k)
    (i : x ∈ S) (j : y ∈ S) (d : x ≠ y) : near G S x ≠ near G S y := by
  intro a
  let U := (S.erase x).erase y
  have e : y ∈ S.erase x := mem_erase.mpr ⟨d.symm,j⟩
  have r : #U = 8 := by unfold U;rw [card_erase_of_mem e,card_erase_of_mem i,s]
  have z : U ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have g : Dense (edges G U) 1 := by
    have p := sum_congr (s₁:=S) rfl v
    rw [handshake,sum_const,smul_eq_mul,s] at p
    have b := Bounds667.remove G i
    have c := Bounds667.remove G e
    have t := mono G (erase_subset x S) y
    rw [v x i] at b
    rw [v y j] at t
    have := card_le_card (graph_nodes G U)
    change _ + #(edges G U) = _ at c
    exact ⟨card_pos.mp (by omega),by omega⟩
  have u : x ∉ near G S x := fun t => (mem_near.mp t).2.ne rfl
  have b : y ∉ near G S x := by rw [a];exact fun t => (mem_near.mp t).2.ne rfl
  have h : spokes y (near G S x) ⊆ edges G S := by rw [a];exact star_edges j
  refine (not_le.mpr m) (separate (Pairs.graph G S) l (union_subset (star_edges i) h)
    (edge_mono G z) (double_star u b d (v x i)) g ?_)
  apply Finset.disjoint_left.mpr
  intro e t o
  rcases mem_union.mp t with he|he
  · exact notMem_erase _ _ (mem_erase.mp (edge_subset o (contact he))).2
  exact notMem_erase _ _ (edge_subset o (contact he))

#print axioms rank_two
#print axioms separate
#print axioms double_star
#print axioms no_twins
end Bounds614.Six
