import ErdosGraph3.GapBlockAlong

/-!
# Two classes of duplicate vertices

We formalize the one-step bound of Xu, Shao and Radziszowski,
More Constructive Lower Bounds on Classical Ramsey Numbers,
Corollary 3 (2011). Split k duplicate vertices into a class
of two and a class of k−2. Both classes have at least two
vertices. This is an ingredient in the extension results
for Erdős 545.
-/

noncomputable section
namespace RamseyGaps.Clone
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k m n a b : ℕ}
  {z : Fin k ↪ V} {A : Finset V} {X Y : Finset (Fin k)}

def part (i : Fin k) : Bool := decide (i.val < 2)

lemma inside (p : 4 ≤ k)
    (h : ∀ i ∈ Y, ∀ j ∈ Y, part i = part j) : #Y+2 ≤ k := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  let d : Fin k := ⟨3,by omega⟩
  have l : Disjoint Y {a,b} ∨ Disjoint Y {c,d} := by
    by_cases s : ∃ i ∈ Y, part i = true
    · obtain ⟨i,t,e⟩ := s
      right
      refine disjoint_left.mpr fun j m u => ?_
      have v := (h j m i t).trans e
      rcases mem_insert.mp u with rfl|u
      · simp [part,c] at v
      obtain rfl := mem_singleton.mp u
      simp [part,d] at v
    left
    refine disjoint_left.mpr fun j m u => s ⟨j,m,?_⟩
    rcases mem_insert.mp u with rfl|u
    · simp [part,a]
    obtain rfl := mem_singleton.mp u
    simp [part,b]
  have w (u v : Fin k) (e : u ≠ v) (t : Disjoint Y {u,v}) : #Y+2 ≤ k := by
    have g := card_le_univ (Y ∪ {u,v})
    rwa [card_union_of_disjoint t,card_pair e,Fintype.card_fin] at g
  exact l.elim (w a b (by simp [a,b])) (w c d (by simp [c,d]))

lemma across (h : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → part i ≠ part j) : #Y ≤ 2 := by
  have f : Set.InjOn part (Y : Set (Fin k)) := fun _ i _ j e =>
    Classical.byContradiction fun n => h _ i _ j n e
  have u := card_le_univ (Y.image part)
  rwa [card_image_of_injOn f,Fintype.card_bool] at u

#print axioms inside
#print axioms across
end RamseyGaps.Clone
