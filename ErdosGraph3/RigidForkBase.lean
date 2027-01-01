import ErdosGraph3.RigidTriangleExceptional

/-!
# Replacing two vertices by a blue pair

The old colouring and both new red neighbourhoods are
arbitrary. A red clique uses at most one new vertex.
A blue clique may use both.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

variable {J' : Finset (W ⊕ Bool)} {F : Bool → Finset W}

def adjoin (C : SimpleGraph W) (F : Bool → Finset W) : SimpleGraph (W ⊕ Bool) where
  Adj a b := match a,b with
    | .inl x,.inl y => C.Adj x y
    | .inl x,.inr i => x ∈ F i
    | .inr i,.inl x => x ∈ F i
    | .inr _,.inr _ => False
  symm := ⟨by
    rintro (a|a) (b|b) t
    · exact C.adj_symm t
    · exact t
    · exact t
    exact t⟩
  loopless := ⟨by rintro (x|x);exact C.irrefl;exact fun e => e⟩

lemma old_part (i : J' ⊆ D.disjSum univ) : J'.toLeft ⊆ D :=
  fun _ j => inl_mem_disjSum.mp (i (mem_toLeft.mp j))

lemma red_limit (p : 3 ≤ n) (d : Limited C D (n-1))
    (a : ∀ i, Limited C (F i) (n-2)) :
    Limited (adjoin C F) (D.disjSum univ) (n-1) := by
  intro J i c
  have w := J.card_toLeft_add_card_toRight
  have e : C.IsClique (J.toLeft : Set W) :=
    fun _ j _ l t => c (mem_toLeft.mp j) (mem_toLeft.mp l) (by simpa using t)
  rcases J.toRight.eq_empty_or_nonempty with z|⟨u,m⟩
  · have := d (old_part i) e
    rw [z,card_empty] at w
    omega
  have t : #J.toRight ≤ 1 := card_le_one.mpr (fun _ j _ l =>
    Classical.byContradiction fun r => c (mem_toRight.mp j) (mem_toRight.mp l) (by simpa using r))
  have h : J.toLeft ⊆ F u := fun _ j => c (mem_toLeft.mp j) (mem_toRight.mp m) (by simp)
  have := a _ h e
  omega

lemma blue_limit (p : 3 ≤ n) (d : Limited Cᶜ D (n-1))
    (a : ∀ i, Limited Cᶜ (D \ F i) (n-2))
    (b : Limited Cᶜ (D \ (F true ∪ F false)) (n-3)) :
    Limited (adjoin C F)ᶜ (D.disjSum univ) (n-1) := by
  intro J i c
  have w := J.card_toLeft_add_card_toRight
  have e : Cᶜ.IsClique (J.toLeft : Set W) :=
    fun _ j _ l t => ⟨t,(c (mem_toLeft.mp j) (mem_toLeft.mp l) (by simpa using t)).2⟩
  have f (u) (m : u ∈ J.toRight) : J.toLeft ⊆ D \ F u :=
    fun _ j => mem_sdiff.mpr ⟨old_part i j,
      (c (mem_toLeft.mp j) (mem_toRight.mp m) (by simp)).2⟩
  rcases J.toRight.eq_empty_or_nonempty with z|⟨u,m⟩
  · have := d (old_part i) e
    rw [z,card_empty] at w
    omega
  have h := a u (f u m) e
  by_cases r : #J.toRight ≤ 1
  · omega
  have j : J.toRight = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_bool];omega)
  have t : J.toLeft ⊆ D \ (F true ∪ F false) := by
    intro v l
    exact mem_sdiff.mpr ⟨old_part i l,fun y => (mem_union.mp y).elim
      (mem_sdiff.mp (f true (by simp [j]) l)).2 (mem_sdiff.mp (f false (by simp [j]) l)).2⟩
  have := b t e
  rw [j,card_univ,Fintype.card_bool] at w
  omega

#print axioms red_limit
#print axioms blue_limit
end Bounds545.Rigid
