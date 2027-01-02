import ErdosGraph3.SplitModelInduced

/-!
# Factoring a product by its unique leaf incidences

Every participating pair or triple is internal to the centre or
contains exactly one leaf. Thus every induced product is its core
factor times the product of the individual selected leaf factors.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable {U V R T : Finset (Finset I)} {G W : Finset I → (I → X) → ℝ}

variable {O Z : Finset I}

variable {i : I} {P : Finset I}

def touch (U : Finset (Finset I)) (i : I) := U.filter (i ∈ ·)

def Sparse (Z : Finset I) (U : Finset (Finset I)) :=
  ∀ e ∈ U, (Z ∩ e).card ≤ 1

theorem attached (q : Sparse Z U) (w : ∀ j, j ∈ Z ∨ j ∈ O)
    (u : i ∈ Z) (v : e ∈ touch U i) : e ⊆ insert i O := by
  obtain ⟨m,n⟩ := mem_filter.mp v
  intro j hj
  rcases w j with a|b
  · exact mem_insert.mpr (Or.inl
      (card_le_one.mp (q e m) j (mem_inter.mpr ⟨a,hj⟩) i (mem_inter.mpr ⟨u,n⟩)))
  exact mem_insert_of_mem b

theorem host_split (q : Sparse Z U) (w : ∀ j, j ∈ Z ∨ j ∈ O)
    (u : i ∈ Z) (P : Finset I) :
    host U (O ∪ insert i P) = touch U i ∪ host U (O ∪ P) := by
  ext e
  constructor
  · intro h
    obtain ⟨m,n⟩ := mem_filter.mp h
    by_cases g : i ∈ e
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,g⟩))
    apply mem_union.mpr
    right
    refine mem_filter.mpr ⟨m,?_⟩
    intro j hj
    rcases mem_union.mp (n hj) with a|b
    · exact mem_union_left _ a
    exact mem_union_right _ ((mem_insert.mp b).resolve_left (fun k => g (k ▸ hj)))
  · intro h
    rcases mem_union.mp h with a|b
    · refine mem_filter.mpr ⟨(mem_filter.mp a).1,(attached q w u a).trans ?_⟩
      exact insert_subset (by simp) subset_union_left
    · exact mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.trans
        (union_subset_union Subset.rfl (subset_insert _ _))⟩

theorem apart_touch (i₀ : i ∉ O) (p : i ∉ P) (U : Finset (Finset I)) :
    Disjoint (touch U i) (host U (O ∪ P)) := by
  refine disjoint_left.mpr ?_
  intro e h v
  exact (not_or.mpr ⟨i₀,p⟩) (mem_union.mp ((mem_filter.mp v).2 (mem_filter.mp h).2))

theorem factor (q : Sparse Z U) (w : ∀ j, j ∈ Z ∨ j ∈ O)
    (d : Disjoint Z O) (s : P ⊆ Z) (G : Finset I → (I → X) → ℝ) (x : I → X) :
    layers G (host U (O ∪ P)) x = layers G (host U O) x *
      ∏ i ∈ P, layers G (touch U i) x := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P n ih =>
    obtain ⟨g,k⟩ := insert_subset_iff.mp s
    have f := apart_touch (show i ∉ O from disjoint_left.mp d g) n U
    rw [host_split q w g,prod_insert n]
    unfold layers
    rw [prod_union f]
    unfold layers at ih
    rw [ih k]
    ring

#print axioms host_split
#print axioms factor
end Bounds562.Star.Model
