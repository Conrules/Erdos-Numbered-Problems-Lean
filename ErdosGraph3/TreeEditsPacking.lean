import ErdosGraph3.TreeEditsBlock

/-!
# Monochromatic packings with bounded intersections

Two different members cannot share an r-subset. The choice r = 3
allows common vertices and pairs but excludes common triples. A maximum such packing has a blocking shadow.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

def Pack (c : Finset V → Bool) (T : Finset V) (k r : ℕ) (G : Finset (Finset V)) :=
  (∀ X ∈ G, X ⊆ T ∧ #X = k ∧ ∃ z, MonoOn 3 c X z) ∧
  ∀ X ∈ G, ∀ Y ∈ G, X ≠ Y → #(X ∩ Y) < r

def shadow (r : ℕ) (G : Finset (Finset V)) := G.biUnion (fun X => X.powersetCard r)

lemma Pack.bound (w : Pack c T k r G) : #(shadow r G) ≤ #G*k.choose r := by
  apply card_biUnion_le_card_mul
  intro X i
  rw [card_powersetCard,(w.1 X i).2.1]

lemma Pack.add (w : Pack c T k r G) (i : X ⊆ T) (j : #X = k)
    (h : ∃ z, MonoOn 3 c X z) (a : ∀ E ∈ shadow r G, ¬ E ⊆ X) :
    Pack c T k r (insert X G) := by
  have v : ∀ Y ∈ G, #(X ∩ Y) < r := by
    intro Y y
    by_contra! l
    obtain ⟨E,e,q⟩ := exists_subset_card_eq (show r ≤ #(X ∩ Y) from l)
    apply a E _ (e.trans inter_subset_left)
    exact mem_biUnion.mpr ⟨Y,y,mem_powersetCard.mpr ⟨e.trans inter_subset_right,q⟩⟩
  constructor
  · intro Y y
    rcases mem_insert.mp y with rfl|g
    · exact ⟨i,j,h⟩
    exact w.1 Y g
  intro Y y U u b
  rcases mem_insert.mp y with rfl|g <;> rcases mem_insert.mp u with rfl|q
  · exact (b rfl).elim
  · exact v U q
  · rw [inter_comm]; exact v Y g
  exact w.2 Y g U q b

theorem pack_block (c : Finset V → Bool) (T : Finset V) (p : r ≤ k) :
    ∃ G, Pack c T k r G ∧ Block c T k r (shadow r G) := by
  let D := T.powerset.powerset.filter (Pack c T k r)
  have f : ∀ G, G ∈ D ↔ Pack c T k r G := by
    intro G
    unfold D
    rw [mem_filter,mem_powerset]
    exact and_iff_right_of_imp fun g _ i => mem_powerset.mpr (g.1 _ i).1
  have e : ∅ ∈ D := (f _).mpr (by simp [Pack])
  obtain ⟨G,g,u⟩ := exists_max_image D card ⟨_,e⟩
  have w := (f G).mp g
  refine ⟨G,w,?_,?_⟩
  · intro E a
    obtain ⟨X,x,h⟩ := mem_biUnion.mp a
    obtain ⟨i,j⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨i.trans (w.1 X x).1,j⟩
  intro X i j h
  by_contra! a
  have b : X ∉ G := by
    intro x
    obtain ⟨E,l,q⟩ := exists_subset_card_eq (p.trans_eq j.symm)
    exact a E (mem_biUnion.mpr ⟨X,x,mem_powersetCard.mpr ⟨l,q⟩⟩) l
  have m := u _ ((f _).mpr (w.add i j h a))
  rw [card_insert_of_notMem b] at m
  omega

#print axioms Pack.bound
#print axioms pack_block
end Bounds564.Edits
