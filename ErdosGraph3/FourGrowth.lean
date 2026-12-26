import ErdosGraph3.FourEleven
import ErdosGraph3.RainbowGrowth
import Mathlib.Data.List.Nodup

/-!
# Applying a rainbow four-vertex theorem to larger graphs

Any four vertices can serve as a starting set. All remaining vertices
are added with at most one earlier neighbour. In particular one can
add tree components or attach trees at any vertices of a K4.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {V X : Type*} [Fintype V] [Fintype X]
  {G : SimpleGraph X} {d : ℕ} {c : V → V → Four.C} {B : Finset X}

omit [Fintype V] [Fintype X] in
private theorem place_set [Nonempty V] (B : Finset X) (Z : Finset V) (eq : #B = #Z) :
    ∃ f : X → V, Set.InjOn f B ∧ ∀ i ∈ B, f i ∈ Z := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let e : B ≃ Z := Fintype.equivOfCardEq (by simpa using eq)
  let f := fun i => if h : i ∈ B then (e ⟨i,h⟩).val else v
  refine ⟨f,?_,?_⟩
  · intro i hi j hj q
    change i ∈ B at hi
    change j ∈ B at hj
    simp only [f,dif_pos hi,dif_pos hj] at q
    exact congrArg Subtype.val (e.injective (Subtype.ext q))
  · intro i hi
    simp only [f,dif_pos hi]
    exact (e ⟨i,hi⟩).property

def HasFour {A : Type*} (c : V → V → A) : Prop :=
  ∃ x y z w, [x,y,z,w].Nodup ∧ [c x y,c x z,c x w,c y z,c y w,c z w].Nodup

omit [Fintype X] in
theorem four_start [Nonempty V] {A : Type*} {c : V → V → A} (h : Balanced c d)
    (four : HasFour c) (G : SimpleGraph X) (sz : #B = 4) :
    ∃ f, Placed G c B f := by
  obtain ⟨x,y,z,w,dist,col⟩ := four
  let Z := [x,y,z,w].toFinset
  let edges : List (Sym2 V) := [s(x,y),s(x,z),s(x,w),s(y,z),s(y,w),s(z,w)]
  let lab : Sym2 V → A := Sym2.lift ⟨c,h.symm⟩
  have nd : (edges.map lab).Nodup := col
  have cover : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → s(u,v) ∈ edges := by
    intro u hu v hv ne
    simp [Z] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [edges] <;> grind
  obtain ⟨f,inj,into⟩ := place_set B Z (sz.trans (List.toFinset_card_of_nodup dist).symm)
  refine ⟨f,inj,?_⟩
  intro i hi j hj ij k hk l hl kl eq
  have a := cover _ (into _ hi) _ (into _ hj) (fun e => ij.ne (inj hi hj e))
  have b := cover _ (into _ hk) _ (into _ hl) (fun e => kl.ne (inj hk hl e))
  have same := List.inj_on_of_nodup_map nd a b eq
  rcases Sym2.eq_iff.mp same with h | h
  · exact Sym2.eq_iff.mpr (Or.inl ⟨inj hi hk h.1,inj hj hl h.2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨inj hi hl h.1,inj hj hk h.2⟩)

theorem grows_from_four [Nonempty V] (h : Balanced c d)
    (sz : #B = 4) (build : Grows G B univ)
    (edges : G.edgeSet.ncard ≤ 11) (large : Fintype.card X ≤ d) :
    ∃ f, Placed G c univ f := by
  have hd : 0 < d := (show 0 < #B by omega).trans_le ((card_le_univ B).trans large)
  exact build.embed (four_start h (Four.rainbow_eleven h hd) G sz) h (by simpa [Four.C] using edges) large

#print axioms grows_from_four
end Bounds811
