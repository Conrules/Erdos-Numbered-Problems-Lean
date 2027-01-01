import ErdosGraph3.ChromaStableBase
import Mathlib.Combinatorics.Hall.Finite

/-!
# Assigning distinct colours from dense lists

At most b colours may be forbidden in each row, and
each colour may be forbidden in at most a rows. The
condition a+b ≤ p suffices for Hall's criterion on any
set of at most p rows.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

lemma allocate (L : V → Finset ℕ)
    (row : ∀ x ∈ X, p ≤ #(L x) + b)
    (col : ∀ j < p, #(X.filter fun x => j ∉ L x) ≤ a)
    (size : #X ≤ p) (cost : a+b ≤ p) :
    ∃ f : V → ℕ, (∀ x ∈ X, f x ∈ L x) ∧ Set.InjOn f (X : Set V) := by
  let R := fun x : X => L x.val
  have h (T : Finset X) : #T ≤ #(T.biUnion R) := by
    rcases T.eq_empty_or_nonempty with rfl|⟨x,i⟩
    · simp
    by_cases u : #T ≤ a
    · have q : L x ⊆ T.biUnion R :=
        fun _ j => mem_biUnion.mpr ⟨x,i,j⟩
      have := row x x.property
      exact le_trans (by omega) (card_le_card q)
    have g : range p ⊆ T.biUnion R := by
      intro j r
      by_contra! l
      let e : X ↪ V := Function.Embedding.subtype _
      have s : T.map e ⊆ X.filter (fun y => j ∉ L y) := by
        intro y w
        obtain ⟨z,q,rfl⟩ := mem_map.mp w
        exact mem_filter.mpr ⟨z.property,fun v => l (mem_biUnion.mpr ⟨z,q,v⟩)⟩
      have t := (card_le_card s).trans (col j (mem_range.mp r))
      rw [card_map] at t
      exact u t
    have t := card_le_card g
    rw [card_range] at t
    exact le_trans (by simpa using card_le_univ T : #T ≤ #X) (size.trans t)
  obtain ⟨f,q,g⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp h
  refine ⟨fun x => if i : x ∈ X then f ⟨x,i⟩ else 0,?_,?_⟩
  · intro x i
    simp only [dif_pos i]
    exact g ⟨x,i⟩
  intro x i y j
  have a : x ∈ X := i
  have b : y ∈ X := j
  simp only [dif_pos a,dif_pos b]
  exact fun v => congrArg Subtype.val (q v)

#print axioms allocate
end Bounds87.Stable
