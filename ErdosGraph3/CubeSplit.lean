import ErdosGraph3.CubeBlocks
import Mathlib.Data.Finset.Max

/-!
# Cutting ordered sets into blocks

A block needs one pivot and as many coordinates on its left as on
its right. Cutting from the left keeps every future candidate
strictly after this block.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I J : Finset V}

theorem cut (s : ℕ) (z : s ≤ J.card) :
    ∃ L R : Finset V, L ⊆ J ∧ R ⊆ J ∧ L.card = s ∧ s + R.card = J.card ∧
      ∀ a ∈ L, ∀ b ∈ R, a < b := by
  induction s generalizing J with
  | zero => exact ⟨∅,J,empty_subset _,Subset.rfl,rfl,by simp,by simp⟩
  | succ n ih =>
    have ne := card_pos.mp (show 0 < J.card by omega)
    let i := J.min' ne
    have hi : i ∈ J := min'_mem _ _
    have h : (J.erase i).card = J.card - 1 := card_erase_of_mem hi
    obtain ⟨L,R,l,r,c,d,t⟩ := ih (J := J.erase i) (by omega)
    have e : i ∉ L := fun q => notMem_erase _ _ (l q)
    refine ⟨insert i L,R,insert_subset hi (l.trans (erase_subset _ _)),
      r.trans (erase_subset _ _),by rw [card_insert_of_notMem e,c],by omega,?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with g|g
    · subst a
      have u := mem_erase.mp (r hb)
      exact lt_of_le_of_ne (min'_le _ _ u.2) u.1.symm
    · exact t a g b hb

theorem split_block (h : J ⊆ I) {s : ℕ} (z : 2*s+1 ≤ J.card) :
    ∃ (A : Block I) (K : Finset V), A.support ⊆ J ∧ A.lo.card = s ∧ A.hi.card = s ∧
      K ⊆ J ∧ K.card + (2*s+1) = J.card ∧ ∀ a ∈ A.support, ∀ b ∈ K, a < b := by
  obtain ⟨L,T,l,t,c,d,u⟩ := cut (J := J) s (by omega)
  have ne := card_pos.mp (show 0 < T.card by omega)
  let i := T.min' ne
  have hi : i ∈ T := min'_mem _ _
  have g : (T.erase i).card = T.card - 1 := card_erase_of_mem hi
  obtain ⟨R,K,r,k,e,v,w⟩ := cut (J := T.erase i) s (by omega)
  have m (b : V) (hb : b ∈ T.erase i) : i < b :=
    lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  have jt : T.erase i ⊆ J := (erase_subset _ _).trans t
  let A : Block I := ⟨i,L,R,h (t hi),fun a ha => ⟨h (l ha),u a ha i hi⟩,
    fun b hb => ⟨h (jt (r hb)),m b (r hb)⟩⟩
  refine ⟨A,K,insert_subset (t hi) (union_subset l (r.trans jt)),c,e,
    k.trans jt,by omega,?_⟩
  intro a ha b hb
  change a ∈ insert i (L ∪ R) at ha
  rcases mem_insert.mp ha with p|p
  · subst a
    exact m _ (k hb)
  rcases mem_union.mp p with q|q
  · exact u a q b (mem_erase.mp (k hb)).2
  · exact w a q b hb

#print axioms split_block
end Bounds86
