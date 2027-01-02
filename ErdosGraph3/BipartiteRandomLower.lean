import ErdosGraph3.BipartiteRandomUpper

/-!
# The weight contributed by a forced copy

Every subset of the second part contributes to the same
row set and colour. No independence between row sets is needed.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

variable [Fintype V] [Fintype I]

variable {i : I} {f : Paint V I}

lemma captures (p : 0 ≤ z) (e : Disjoint A B)
    (w : ∀ x ∈ A, ∀ y ∈ B, f s(x,y) = i) :
    (1+z)^#B ≤ weight A i z f := by
  have u : B ⊆ univ \ A := fun x h =>
    mem_sdiff.mpr ⟨mem_univ _,fun a => disjoint_left.mp e a h⟩
  unfold weight
  rw [←expansion]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr u)
    (fun _ _ _ => nonneg _ _ i p f))
  apply sum_le_sum
  intro T t
  apply le_of_eq
  symm
  refine if_pos (mem_filter.mpr ⟨mem_univ _,?_⟩)
  intro a b
  obtain ⟨⟨x,y⟩,u',rfl⟩ := mem_image.mp b
  obtain ⟨j,l⟩ := mem_product.mp u'
  exact w x j y (mem_powerset.mp t l)

lemma single (p : 0 ≤ z) (u : #A = s) (v : #B = t) (e : Disjoint A B)
    (w : ∀ x ∈ A, ∀ y ∈ B, f s(x,y) = i) :
    (1+z)^t ≤ score s z f := by
  rw [←v]
  refine (captures p e w).trans ?_
  have r : weight A i z f ≤ ∑ j : I, weight A j z f :=
    single_le_sum (f:=fun j => weight A j z f) (fun j _ => positive _ _ p f) (mem_univ i)
  refine r.trans (single_le_sum (f:=fun D => ∑ j : I, weight D j z f)
    (fun D _ => sum_nonneg fun j _ => positive D j p f) ?_)
  exact mem_powersetCard.mpr ⟨subset_univ _,u⟩

theorem forced_score (h : Forces k s t n) (p : 0 ≤ z) (f : Paint (Fin n) (Fin k)) :
    (1+z)^t ≤ score s z f := by
  let D : TopEdgeLabeling (Fin n) (Fin k) :=
    EdgeLabeling.mk (fun x y _ => f s(x,y)) (fun _ _ _ => congrArg f Sym2.eq_swap)
  obtain ⟨j,⟨g⟩⟩ := h D
  let l : Fin s ↪ Fin n := ⟨fun x => g (.inl x),fun _ _ e => Sum.inl.inj (g.injective e)⟩
  let r : Fin t ↪ Fin n := ⟨fun x => g (.inr x),fun _ _ e => Sum.inr.inj (g.injective e)⟩
  refine single (A:=univ.map l) (B:=univ.map r) (i:=j) p (by simp) (by simp) ?_ ?_
  · rw [Finset.disjoint_left]
    intro x u v
    obtain ⟨a,_,rfl⟩ := mem_map.mp u
    obtain ⟨b,_,w⟩ := mem_map.mp v
    exact (show Sum.inr b ≠ (Sum.inl a : Fin s ⊕ Fin t) by simp) (g.injective w)
  intro x u y v
  obtain ⟨a,_,rfl⟩ := mem_map.mp u
  obtain ⟨b,_,rfl⟩ := mem_map.mp v
  have d : (D.labelGraph j).Adj (l a) (r b) :=
    g.toHom.map_rel' (by simp [completeBipartiteGraph])
  obtain ⟨_,m⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp d
  exact m

#print axioms captures
#print axioms single
#print axioms forced_score
end Bounds558.Sample
