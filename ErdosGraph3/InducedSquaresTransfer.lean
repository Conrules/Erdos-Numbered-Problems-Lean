import ErdosGraph3.InducedSquaresModel

/-!
# Transferring lengths to the two labelled graphs

The labellings are bijections on edges. We can apply the dense
subgraph inequality directly to sums over edge indices.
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

/-- Every nonempty edge set on at most as many vertices as edges
has total length at least the threshold. -/
def Loops (c : Bool) (u : Fin 12 → ℕ) (a : ℕ) :=
  ∀ P : Finset (Fin 12), P.Nonempty → #(P.biUnion (ends c)) ≤ #P → a ≤ ∑ i ∈ P, u i

def total (u : Fin 12 → ℕ) := ∑ i, u i
variable {c : Bool} {u : Fin 12 → ℕ} {a : ℕ}

lemma convert_dense {g : Fin 8 → V} (b : Function.Injective g)
    {P : Finset (Fin 12)} (l : P.Nonempty) (e : #(P.biUnion (ends c)) ≤ #P) :
    Dense (P.image (image g ∘ ends c)) 0 := by
  refine ⟨l.image _,?_⟩
  have t : nodes (P.image (image g ∘ ends c)) ⊆ (P.biUnion (ends c)).image g := by
    intro x j
    obtain ⟨_,v,w⟩ := mem_nodes.mp j
    obtain ⟨i,h,rfl⟩ := mem_image.mp v
    obtain ⟨y,m,rfl⟩ := mem_image.mp w
    exact mem_image.mpr ⟨y,mem_biUnion.mpr ⟨i,h,m⟩,rfl⟩
  rw [Nat.add_zero,card_image_of_injective _ ((image_injective b).comp (ends_inj c))]
  exact (card_le_card t).trans (card_image_le.trans e)

theorem pullback (h : Cubic G S) (l : Lower w (edges G S) k) :
    ∃ c u, Loops c u (2*k) ∧ total u = mass w (edges G S) ∧
      ((∀ e ∈ edges G S, Even (w e)) → ∀ i, Even (u i)) := by
  obtain ⟨c,g,b,m,v⟩ := classification h
  let f := image g ∘ ends c
  have i : Function.Injective f := (image_injective b).comp (ends_inj c)
  have j (n) : f n ∈ edges G S := by
    simp only [f,Function.comp_apply,ends,image_insert,image_singleton]
    exact to_pair (m _) (m _) (v n)
  have r : univ.image f = edges G S := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => j _)
    rw [card_image_of_injective _ i,cubic_count h,card_univ,Fintype.card_fin]
  refine ⟨c,w ∘ f,?_,?_,fun e n => e _ (j n)⟩
  · intro P s a
    have q : P.image f ⊆ edges G S := image_subset_iff.mpr fun _ _ => j _
    have t := l.dense (Pairs.graph _ _) q (convert_dense b s a)
    rw [mass,sum_image i.injOn] at t
    exact t
  rw [mass,←r,sum_image i.injOn]
  rfl

lemma halve (h : Loops c u (2*k)) (b : ∀ i, Even (u i)) :
    ∃ v, Loops c v k ∧ total u = 2*total v := by
  choose v s using b
  have r (P : Finset (Fin 12)) : ∑ i ∈ P, u i = 2 * ∑ i ∈ P, v i := by
    simp_rw [s,sum_add_distrib,two_mul]
  refine ⟨v,?_,r _⟩
  intro P i j
  have m := h _ i j
  rw [r] at m
  omega

#print axioms convert_dense
#print axioms pullback
#print axioms halve
end Bounds614.Squares
