import ErdosGraph3.ChromaTuttePad

/-!
# Returning a Tutte cut to the original vertices

Each component of the remaining graph is represented on
the original side. Two nonadjacent old vertices that
survive must have the same component label.
-/

noncomputable section
namespace Bounds87.Separator
open Finset SimpleGraph Real
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V] {u : Set (V ⊕ Fin d)}

def tag (G : SimpleGraph V) (u : Set (V ⊕ Fin d)) (x : V) :
    Option (tail (pad G d) u).ConnectedComponent :=
  if h : Sum.inl x ∈ u then none else
    some ((tail (pad G d) u).connectedComponentMk ⟨Sum.inl x,Set.mem_univ _,h⟩)

lemma same (i : x ∈ u.toFinset.toLeftᶜ) (j : y ∈ u.toFinset.toLeftᶜ)
    (e : Gᶜ.Adj x y) : tag G u x = tag G u y := by
  have a : Sum.inl x ∉ u := by simpa using i
  have b : Sum.inl y ∉ u := by simpa using j
  rw [tag,tag,dif_neg a,dif_neg b]
  apply congrArg some
  apply ConnectedComponent.connectedComponentMk_eq_of_adj
  exact Subgraph.deleteVerts_adj.mpr
    ⟨Set.mem_univ _,a,Set.mem_univ _,b,old_pair.mpr e⟩

lemma present (w : Fintype.card V + d = 2*k) (h : (pad G d).IsTutteViolator u)
    (c : (tail (pad G d) u).ConnectedComponent) :
    some c ∈ u.toFinset.toLeftᶜ.image (tag G u) := by
  induction c using ConnectedComponent.ind with
  | _ v =>
    obtain ⟨x|i,g⟩ := v
    · have a : Sum.inl x ∉ u := g.2
      refine mem_image.mpr ⟨x,by simpa using a,?_⟩
      rw [tag,dif_neg a]
    exact (g.2 (all_right w h i)).elim

theorem labels (p : ¬ G.Colorable k) (w : Fintype.card V + d = 2*k) :
    ∃ (A : Finset V) (W : Type) (f : V → W),
      #A+d+2 ≤ #(Aᶜ.image f) ∧
      ∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, Gᶜ.Adj x y → f x = f y := by
  obtain ⟨u,h⟩ := cut p w
  refine ⟨u.toFinset.toLeft,_,tag G u,?_,fun _ i _ j => same i j⟩
  rw [cut_size w h]
  apply (cut_gap (even w) h).trans
  rw [Set.ncard_eq_toFinset_card]
  apply card_le_card_of_injOn some
  · intro c _
    rw [mem_coe]
    convert present w h c using 1
    congr 2
    exact Subsingleton.elim _ _
  intro _ _ _ _ e
  exact Option.some.inj e

#print axioms same
#print axioms present
#print axioms labels
end Bounds87.Separator
