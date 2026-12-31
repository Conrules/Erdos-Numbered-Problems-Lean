import ErdosGraph3.ConfigPartiteMinimum

/-!
# Local transversals of a coloured family

Keep the edges meeting every colour class. On a fixed set U
each surviving edge is the image of a choice of one point
per colour in U.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

def hits (χ : V → Fin r) (e : Finset V) := ∀ i, ∃ x ∈ e, χ x = i

def rainbow (χ : V → Fin r) (H : Finset (Finset V)) := H.filter (hits χ)

def classes (χ : V → Fin r) (U : Finset V) (i : Fin r) := U.filter (χ · = i)

def cross (L : Fin r → Finset V) :=
  (Fintype.piFinset L).image (fun z => univ.image z)

lemma class_sum (χ : V → Fin r) (U : Finset V) :
    ∑ i, #(classes χ U i) = #U := by
  simp only [classes,card_filter]
  rw [sum_comm]
  simp

lemma cross_le (L : Fin r → Finset V) : #(cross L) ≤ ∏ i, #(L i) := by
  rw [← Fintype.card_piFinset]
  exact card_image_le

theorem local_cross (h : Uniform H r) (χ : V → Fin r) (U : Finset V) :
    (rainbow χ H).filter (· ⊆ U) ⊆ cross (classes χ U) := by
  intro e i
  obtain ⟨m,j⟩ := mem_filter.mp i
  obtain ⟨k,t⟩ := mem_filter.mp m
  choose z a b using t
  have u : Function.Injective z := by
    intro i j w
    exact (b i).symm.trans ((congrArg χ w).trans (b j))
  refine mem_image.mpr ⟨z,Fintype.mem_piFinset.mpr (fun l =>
    mem_filter.mpr ⟨j (a l),b l⟩),?_⟩
  refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => a i)) ?_
  rw [h k,card_image_of_injective _ u,card_univ,Fintype.card_fin]

#print axioms class_sum
#print axioms cross_le
#print axioms local_cross
end Bounds1157.Partite
