import ErdosGraph3.LocalGirthMoore

/-!
# Erdős 614 and induced subgraphs of minimum degree two

Use the exact degree predicate in Formal Conjectures, Problem 614.
The complementary formulation retains the exact size k+2.
We use finite-set graph counts from the work on Problems 544 and 667.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

/-- A forbidden set in the complement has minimum degree two. -/
def Avoids (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∀ ⦃A⦄, A ⊆ S → #A = k+2 → ¬ Floor G A 2

def Orders (n k : ℕ) := {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
  ∀ S : Finset (Fin n), #S = k+2 →
    ∃ v : S, k ≤ (G.induce (S : Set (Fin n))).degree v}

lemma induced (G : SimpleGraph V) (S : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x = deg G S x := by
  rw [←card_neighborFinset_eq_degree]
  exact card_bij' (fun (y : S) _ => y.val)
    (fun y e => (⟨y,(mem_near.mp e).1⟩ : S))
    (fun y a => mem_near.mpr ⟨y.property,((G.induce (S : Set V)).mem_neighborFinset _ _).mp a⟩)
    (fun y b => ((G.induce (S : Set V)).mem_neighborFinset _ _).mpr (mem_near.mp b).2)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem original [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (∀ S : Finset V, #S = k+2 → ∃ x : S, k ≤ (G.induce (S : Set V)).degree x) ↔
    Avoids Gᶜ univ k := by
  constructor
  · intro h S _ e f
    obtain ⟨x,p⟩ := h S e
    rw [induced] at p
    have a := deg_add G x.property
    have j := f _ x.property
    omega
  intro h S e
  have z := h (subset_univ S) e
  unfold Floor at z
  push Not at z
  obtain ⟨x,i,l⟩ := z
  refine ⟨⟨x,i⟩,?_⟩
  rw [induced]
  exact (show k ≤ deg G S x by have := deg_add G i; omega)

theorem global_count [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(edges G univ) = #G.edgeFinset := by
  have e (x : V) : deg G univ x = G.degree x := by
    rw [←card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    simp [mem_near]
  have w := handshake G univ
  simp_rw [e] at w
  rw [G.sum_degrees_eq_twice_card_edges] at w
  omega

theorem orders_iff : m ∈ Orders n k ↔ ∃ G : SimpleGraph (Fin n), Avoids G univ k ∧
    m + #(edges G univ) = n.choose 2 := by
  constructor
  · rintro ⟨G,rfl,h⟩
    refine ⟨Gᶜ,(original G k).mp h,?_⟩
    rw [←global_count,add_comm,Bounds667.split,card_univ,Fintype.card_fin]
  rintro ⟨G,e,h⟩
  refine ⟨Gᶜ,?_,(original _ k).mpr (by simpa using e)⟩
  have w := Bounds667.split G univ
  rw [card_univ,Fintype.card_fin] at w
  have u (J : SimpleGraph (Fin n)) : #J.edgeFinset = #(edges J univ) := (global_count J).symm
  exact (u Gᶜ).trans (Nat.add_right_cancel (w.trans h.symm))

#print axioms induced
#print axioms original
#print axioms global_count
#print axioms orders_iff
end Bounds614
