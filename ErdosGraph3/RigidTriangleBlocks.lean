import ErdosGraph3.RigidTriangleCover

/-!
# Large rectangles between two transversals

Take the two disjoint differences between two blue clique
transversals. A rectangle whose side sizes sum to more than
the size of one difference has at least one red pair and
one blue pair. For red use the clique bound. For blue use
the minimum size of a transversal.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d r t N : ℕ} {e : V → W} {b₀ : Bool}


variable (h : State C S n)
include h

theorem State.rectangle
    (y : Transversal C (S \ low C S n) n Y)
    (z : Transversal C (S \ low C S n) n Z)
    (a : T ⊆ Y \ Z) (b : U ⊆ Z \ Y) (p : #(Y \ Z) < #T+#U) :
    (∃ v ∈ T, ∃ w ∈ U, C.Adj v w) ∧ (∃ v ∈ T, ∃ w ∈ U, Cᶜ.Adj v w) := by
  have e : T ⊆ Y := a.trans sdiff_subset
  have f : U ⊆ Z := b.trans sdiff_subset
  have d : Disjoint T U := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (a i)).2 (f j)
  have g := card_sdiff_add_card_inter Y Z
  have l := y.size
  have r := z.size
  constructor
  · by_contra! w
    let P := (Y ∩ Z) ∪ T
    have i : P ⊆ Y := union_subset inter_subset_left e
    have k : Cᶜ.IsClique (↑(P ∪ U) : Set W) := by
      have u (v) (j : v ∈ P) (q) (t : q ∈ U) (o : v ≠ q) : Cᶜ.Adj v q := by
        rcases mem_union.mp j with j|j
        · exact z.clique (mem_inter.mp j).2 (f t) o
        exact ⟨o,w v j q t⟩
      intro v j q t o
      rcases mem_union.mp j with j|j <;> rcases mem_union.mp t with t|t
      · exact y.clique (i j) (i t) o
      · exact u _ j _ t o
      · exact (u _ t _ j o.symm).symm
      exact z.clique (f j) (f t) o
    have q := h.blue ((union_subset (i.trans y.sub) (f.trans z.sub)).trans sdiff_subset) k
    have h₁ : Disjoint P U := disjoint_left.mpr fun _ j t => (mem_sdiff.mp (b t)).2 (i j)
    have h₂ : Disjoint (Y ∩ Z) T := disjoint_left.mpr fun _ j t =>
      (mem_sdiff.mp (a t)).2 (mem_inter.mp j).2
    rw [card_union_of_disjoint h₁] at q
    unfold P at q
    rw [card_union_of_disjoint h₂] at q
    omega
  by_contra! w
  have q : Cover C (S \ low C S n) n ((Y \ T) ∪ (Z \ U)) := by
    intro B j k s
    obtain ⟨v,hv,i⟩ := y.meets B j k s
    obtain ⟨u,hu,m⟩ := z.meets B j k s
    by_cases t : v ∈ T
    · have g' : u ∉ U := fun u' => w v t u u'
        (k hv hu (fun o => disjoint_left.mp d t (o.symm ▸ u')))
      exact ⟨u,hu,mem_union_right _ (mem_sdiff.mpr ⟨m,g'⟩)⟩
    exact ⟨v,hv,mem_union_left _ (mem_sdiff.mpr ⟨i,t⟩)⟩
  have u := h.minimum q
  have q' := card_union_add_card_inter (Y \ T) (Z \ U)
  have t : Y ∩ Z ⊆ (Y \ T) ∩ (Z \ U) := by
    intro v i
    obtain ⟨j,k⟩ := mem_inter.mp i
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨j,fun t => (mem_sdiff.mp (a t)).2 k⟩,
      mem_sdiff.mpr ⟨k,fun t => (mem_sdiff.mp (b t)).2 j⟩⟩
  have := card_le_card t
  have := card_sdiff_add_card_eq_card e
  have := card_sdiff_add_card_eq_card f
  omega

#print axioms State.rectangle
end Bounds545.Rigid
