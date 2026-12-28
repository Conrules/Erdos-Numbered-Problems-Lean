import ErdosGraph3.SizeCore
import ErdosGraph3.SizeOccupancy

/-!
# A degree-dependent cap for a missing target

If the complement does not contain the target, even the core cannot fit
into the pruned set. Any independent set there can host all its vertices.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

open Bounds112

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A : Finset W} {I S : Finset V} {N D : ℕ}

lemma fits_independent (H : SimpleGraph W) (ne : S.Nonempty) (sub : I ⊆ S)
    (h : Independent G.Adj I) (sz : #A ≤ #I) : Fits H G A S := by
  have e : Fintype.card A ≤ Fintype.card I := by simpa using sz
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  obtain ⟨p,_⟩ := ne
  let g (x : W) := if hx : x ∈ A then (f ⟨x,hx⟩).val else p
  have on (x : W) (hx : x ∈ A) : g x = (f ⟨x,hx⟩).val := dif_pos hx
  have inj : Set.InjOn g A := by
    intro x hx y hy eq
    rw [on x hx,on y hy] at eq
    exact congrArg Subtype.val (f.injective (Subtype.ext eq))
  have inside (x : W) (hx : x ∈ A) : g x ∈ I := by
    rw [on x hx]
    exact (f ⟨x,hx⟩).property
  exact ⟨g,inj,fun x hx => sub (inside x hx),fun x hx y hy a =>
    h _ (inside _ hx) _ (inside _ hy) (fun e => a.ne (inj hx hy e))⟩

lemma cap_of_missing [Fintype W] [DecidableRel H.Adj] (pos : 0 < N)
    (sz : N ≤ 2 * #S) (order : 6 * Fintype.card W ≤ N)
    (red : ∀ x ∈ S, deg G S x ≤ D) (miss : ¬ H ⊑ Gᶜ) :
    ∃ k : ℕ, 2 ≤ k ∧ Cap G S k ∧ k*N ≤ 6 * D * #H.edgeFinset := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  have strict (I : Finset V) (sub : I ⊆ S) (h : Independent G.Adj I) :
      #I < #(core H N D) := lt_of_not_ge fun sz' =>
    miss (core_extend sz order red (fits_independent H ne sub h sz'))
  refine ⟨_,?_,fun I sub h => (strict I sub h).le,core_volume H N D⟩
  obtain ⟨p,hp⟩ := ne
  have ind : Independent G.Adj {p} := by simp [Independent]
  have a := strict {p} (singleton_subset_iff.mpr hp) ind
  rwa [card_singleton] at a

#print axioms fits_independent
#print axioms cap_of_missing
end Bounds567
