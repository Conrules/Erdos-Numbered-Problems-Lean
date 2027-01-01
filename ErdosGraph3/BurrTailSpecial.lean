import ErdosGraph3.BurrTailThin

/-!
# Aligning the exceptional vertex with two neighbours

Two chosen incident edges can be mapped to any two
crossings from an external vertex to a host clique.
A partial injection arranges the endpoints inside it.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


lemma placed (t : #A ≤ #X) (k : C.IsClique (X : Set W))
    (u : Bounds567.deg G A x ≤ #(near C X v)) :
    ∃ e : V → W, Places G A C X e ∧ ∀ y ∈ A, G.Adj x y → C.Adj v (e y) := by
  obtain ⟨f,s⟩ := Bounds545.place t (Bounds567.near_subset (G := G) (x := x))
    (filter_subset (C.Adj v) X) u
  let e (y : V) := if a : y ∈ A then (f ⟨y,a⟩).val else v
  have r (y : V) (a : y ∈ A) : e y = (f ⟨y,a⟩).val := dif_pos a
  have j (y : V) (a : y ∈ A) : e y ∈ X := by
    rw [r y a]
    exact (f ⟨y,a⟩).property
  have i : Set.InjOn e (A : Set V) := by
    intro y a z b q
    rw [r y a,r z b] at q
    exact congrArg (fun y : A => y.val) (f.injective (Subtype.ext q))
  refine ⟨e,⟨j,i,fun y a z b h => k (j y a) (j z b) (fun o => h.ne (i a b o))⟩,?_⟩
  intro y a g
  rw [r y a]
  exact (mem_filter.mp (s ⟨y,a⟩ (Bounds567.mem_near.mpr ⟨a,g⟩))).2

lemma special (j : x ∉ A) (p : Bounds567.deg G A x ≤ 2)
    (h : ¬Thin C S #A) : Lands G (insert x A) C S := by
  unfold Thin at h
  push Not at h
  obtain ⟨X,t,k,s,v,a,b⟩ := h
  have y : 2 ≤ #(near C X v) := by
    by_contra! m
    exact b (fun _ i _ l f g => card_le_one_iff.mp (show #(near C X v) ≤ 1 by omega)
      (mem_near.mpr ⟨i,f⟩) (mem_near.mpr ⟨l,g⟩))
  obtain ⟨e,q,r⟩ := placed s.ge k (p.trans y)
  exact Lands.insert q j (mem_sdiff.mp a).2 t (mem_sdiff.mp a).1 r

#print axioms placed
#print axioms special
end Bounds545.Bridge
