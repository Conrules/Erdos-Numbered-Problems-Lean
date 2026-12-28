import ErdosGraph3.CubePressurePair
import ErdosGraph3.CubeSplit

/-!
# Packing a linearly ordered set with separated blocks

Each chosen block occupies 2s+1 coordinates. The result retains
its position inside a prescribed set of high scoring directions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I J : Finset V}

structure Packed (s : ℕ) (T : Finset (Block I)) (J : Finset V) : Prop where
  inside : ∀ A ∈ T, A.support ⊆ J
  left : ∀ A ∈ T, A.lo.card = s
  right : ∀ A ∈ T, A.hi.card = s
  ordered : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → A.Before B ∨ B.Before A

theorem pack (u : J ⊆ I) (s m : ℕ) (h : m * (2*s+1) ≤ J.card) :
    ∃ T : Finset (Block I), T.card = m ∧ Packed s T J := by
  induction m generalizing J with
  | zero => exact ⟨∅,rfl,by constructor <;> simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨A,K,a,l,r,k,c,t⟩ := split_block u (s := s) (by omega)
    obtain ⟨T,b,p⟩ := ih (k.trans u) (by omega)
    have e (B : Block I) (hb : B ∈ T) : A.Before B :=
      fun i hi j hj => t _ hi _ (p.inside B hb hj)
    have n : A ∉ T := fun g => (e A g).lt.false
    refine ⟨insert A T,by rw [card_insert_of_notMem n,b],?_,?_,?_,?_⟩
    · intro B hb
      rcases mem_insert.mp hb with rfl|d
      · exact a
      · exact (p.inside _ d).trans k
    · intro B hb
      rcases mem_insert.mp hb with rfl|d
      · exact l
      · exact p.left _ d
    · intro B hb
      rcases mem_insert.mp hb with rfl|d
      · exact r
      · exact p.right _ d
    · intro B hb C hc g
      rcases mem_insert.mp hb with rfl|b <;> rcases mem_insert.mp hc with rfl|c
      · exact (g rfl).elim
      · exact .inl (e _ c)
      · exact .inr (e _ b)
      · exact p.ordered _ b _ c g

#print axioms pack
end Bounds86
