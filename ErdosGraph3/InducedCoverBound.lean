import ErdosGraph3.InducedSixNormalize

/-!
# A length bound from six dense subgraphs

We check finite certificates for six dense sets of edges. If
each edge occurs at most twice, summing their required lengths
gives the desired inequality.
-/

noncomputable section
namespace Bounds614.Packing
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

open Six

/-- Edge indices for six nonempty subgraphs, each having at least
as many edges as vertices. An edge may appear at most twice. -/
def Valid (D : Fin 15 → Finset (Fin 10)) (C : Fin 6 → Finset (Fin 15)) : Prop :=
  (∀ i j, D i = D j → i = j) ∧
  (∀ t, (C t).Nonempty ∧ #((C t).biUnion D) ≤ #(C t)) ∧
  (∀ i, #(univ.filter (fun t => i ∈ C t)) ≤ 2)

instance (D : Fin 15 → Finset (Fin 10)) (C : Fin 6 → Finset (Fin 15)) :
    Decidable (Valid D C) := by
  unfold Valid
  infer_instance

lemma distribute {C : Fin 6 → Finset (Fin 15)}
    (h : ∀ i, #(univ.filter (fun t => i ∈ C t)) ≤ 2)
    (u : Fin 15 → ℕ) : ∑ t, ∑ i ∈ C t, u i ≤ 2*∑ i, u i := by
  have s (t) : ∑ i ∈ C t, u i = ∑ i, if i ∈ C t then u i else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [s]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h i)

lemma to_dense {D : Fin 15 → Finset (Fin 10)}
    {g : Fin 10 → V} {P : Finset (Fin 15)} (b : Function.Injective g)
    (i : Function.Injective D) (l : P.Nonempty) (e : #(P.biUnion D) ≤ #P) :
    Dense (P.image (image g ∘ D)) 0 := by
  refine ⟨l.image _,?_⟩
  have t : nodes (P.image (image g ∘ D)) ⊆ (P.biUnion D).image g := by
    intro x j
    obtain ⟨_,v,w⟩ := mem_nodes.mp j
    obtain ⟨a,h,rfl⟩ := mem_image.mp v
    obtain ⟨y,m,rfl⟩ := mem_image.mp w
    exact mem_image.mpr ⟨y,mem_biUnion.mpr ⟨a,h,m⟩,rfl⟩
  rw [Nat.add_zero,card_image_of_injective _ ((image_injective b).comp i)]
  exact (card_le_card t).trans (card_image_le.trans e)

theorem obstruction {D : Fin 15 → Finset (Fin 10)} {C : Fin 6 → Finset (Fin 15)}
    {g : Fin 10 → V} (v : Valid D C) (b : Function.Injective g)
    (y : ∀ i, (D i).image g ∈ edges G S) (l : Lower w (edges G S) k) :
    6*k ≤ mass w (edges G S) := by
  have j : Function.Injective D := fun _ _ => v.1 _ _
  let f := image g ∘ D
  have i : Function.Injective f := (image_injective b).comp j
  have r (P : Finset (Fin 15)) : P.image f ⊆ edges G S := image_subset_iff.mpr fun _ _ => y _
  have a (t) (_ : t ∈ (univ : Finset (Fin 6))) : 2*k ≤ ∑ m ∈ C t, (w ∘ f) m := by
    have h := l.dense (Pairs.graph G S) (r (C t)) (to_dense b j (v.2.1 t).1 (v.2.1 t).2)
    rw [mass,sum_image i.injOn] at h
    exact h
  have q := (sum_le_sum a).trans (distribute v.2.2 (w ∘ f))
  have e := mass_le w (r univ)
  rw [mass,sum_image i.injOn] at e
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at q
  simp only [Function.comp_apply] at q
  omega

#print axioms distribute
#print axioms to_dense
#print axioms obstruction
end Bounds614.Packing
