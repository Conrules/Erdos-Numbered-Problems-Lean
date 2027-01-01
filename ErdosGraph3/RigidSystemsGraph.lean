import ErdosGraph3.RigidSystemsBase

/-!
# Reconstructing a colouring from a transversal family

Make the n indices a red clique. Its red neighbourhoods
outside are the prescribed sets. A blue n-clique cannot
use two indices, and one index leaves a forbidden blue
clique disjoint from its transversal.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}

variable {J : Finset (W ⊕ Fin n)}

def assemble (C : SimpleGraph W) (F : Fin n → Finset W) : SimpleGraph (W ⊕ Fin n) where
  Adj a b := match a,b with
    | .inl x,.inl y => C.Adj x y
    | .inl x,.inr i => x ∈ F i
    | .inr i,.inl x => x ∈ F i
    | .inr i,.inr j => i ≠ j
  symm := ⟨by
    rintro (a|a) (b|b) t
    · exact C.adj_symm t
    · exact t
    · exact t
    exact t.symm⟩
  loopless := ⟨by rintro (x|x);exact C.irrefl;exact fun e => e rfl⟩

lemma left_part (i : J ⊆ T.disjSum univ) : J.toLeft ⊆ T :=
  fun _ j => inl_mem_disjSum.mp (i (mem_toLeft.mp j))

theorem Family.blue (h : Family C T n d F) (p : 3 ≤ n) :
    Limited (assemble C F)ᶜ (T.disjSum univ) (n-1) := by
  intro J i c
  have w := J.card_toLeft_add_card_toRight
  have e : Cᶜ.IsClique (J.toLeft : Set W) :=
    fun _ j _ l t => ⟨t,(c (mem_toLeft.mp j) (mem_toLeft.mp l) (by simpa using t)).2⟩
  rcases J.toRight.eq_empty_or_nonempty with z|⟨u,m⟩
  · have := h.base.2 (left_part i) e
    rw [z,card_empty] at w
    omega
  have t : #J.toRight ≤ 1 := by
    refine card_le_one.mpr fun _ j _ l => Classical.byContradiction fun r => ?_
    exact (c (mem_toRight.mp j) (mem_toRight.mp l) (by simpa using r)).2 r
  have b : J.toLeft ⊆ T \ F u := fun _ j => mem_sdiff.mpr ⟨left_part i j,
    (c (mem_toLeft.mp j) (mem_toRight.mp m) (by simp)).2⟩
  have := (h.sets u).avoid p b e
  omega

theorem Family.red (h : Family C T n d F) (p : 3 ≤ n) (q : d ≤ n-2)
    (i : J ⊆ T.disjSum univ) (c : (assemble C F).IsClique (J : Set (W ⊕ Fin n)))
    (e : #J = n) : J.toLeft = ∅ ∧ J.toRight = univ := by
  have w := J.card_toLeft_add_card_toRight
  have l : C.IsClique (J.toLeft : Set W) :=
    fun _ j _ k t => c (mem_toLeft.mp j) (mem_toLeft.mp k) (by simpa using t)
  have m := h.base.1 (left_part i) l
  obtain ⟨v,r⟩ := card_pos.mp (show 0 < #J.toRight by omega)
  have b (x) (j : x ∈ J.toLeft) (y) (k : y ∈ J.toRight) : x ∈ F y :=
    c (mem_toLeft.mp j) (mem_toRight.mp k) (by simp)
  have z : #J.toLeft ≤ 1 := card_le_one.mpr fun x j y k => Classical.byContradiction
    fun a => ((h.sets v).clique (b x j v r) (b y k v r) a).2 (l j k a)
  rcases J.toLeft.eq_empty_or_nonempty with u|⟨x,j⟩
  · rw [u,card_empty] at w
    exact ⟨u,eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin];omega)⟩
  have a : J.toRight ⊆ incidence F x := fun y k =>
    mem_filter.mpr ⟨mem_univ _,b x j y k⟩
  have := (card_le_card a).trans (h.count x (left_part i j))
  omega

#print axioms Family.blue
#print axioms Family.red
end Bounds545.Rigid
