import ErdosGraph3.PiecesPowerBound

/-!
# Deleting vertices from the red target

Embedding any chosen induced subgraph of P in a common red
neighbourhood allows the other vertices to be restored from
the centres one by one. We use partial copies on both sides.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable {I J : Finset U} {x : U} {y : V}

lemma trim (h : Fits H R A Y) (s : B ⊆ A) : Fits H R B Y := by
  obtain ⟨f,i,t,g⟩ := h
  exact ⟨f,i.mono s,fun z hz => t z (s hz),fun z hz w hw => g z (s hz) w (s hw)⟩

lemma restore_red (hy : y ∈ Y)
    (h : Fits P Rᶜ (I.erase x) (near R Y y)) : Fits P Rᶜ I Y := by
  obtain ⟨f,i,t,g⟩ := h
  let u (z : U) := if z = x then y else f z
  have image (z : U) (hz : z ∈ I) (a : z ≠ x) : f z ∈ Y ∧ R.Adj y (f z) :=
    mem_near.mp (t z (mem_erase.mpr ⟨a,hz⟩))
  refine ⟨u,?_,?_,?_⟩
  · intro z hz w hw e
    unfold u at e
    split_ifs at e with a b b
    · exact a.trans b.symm
    · exact ((image w hw b).2.ne e).elim
    · exact ((image z hz a).2.ne e.symm).elim
    exact i (mem_erase.mpr ⟨a,hz⟩) (mem_erase.mpr ⟨b,hw⟩) e
  · intro z hz
    unfold u
    split
    · exact hy
    exact (image z hz ‹_›).1
  intro z hz w hw l
  unfold u
  split_ifs with a b b
  · exact (l.ne (a.trans b.symm)).elim
  · exact fun e => e.2 (image w hw b).2
  · exact fun e => e.2 (image z hz a).2.symm
  exact g z (mem_erase.mpr ⟨a,hz⟩) w (mem_erase.mpr ⟨b,hw⟩) l

lemma red_or_blue [Nonempty V] [Fintype W]
    (h : Arrow (P.induce (I : Set U)) H n) (sz : n ≤ #Y) :
    Fits P Rᶜ I Y ∨ Fits H R univ Y := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card Y by simpa)
  let u : Fin n ↪ V := e.trans (Function.Embedding.subtype (· ∈ Y))
  rcases h (R.comap u) with r|b
  · obtain ⟨f⟩ := r
    let g (x : U) := if hx : x ∈ I then u (f ⟨x,hx⟩) else Classical.arbitrary V
    have on (x) (hx : x ∈ I) : g x = u (f ⟨x,hx⟩) := dif_pos hx
    refine Or.inl ⟨g,?_,?_,?_⟩
    · intro x hx z hz w
      rw [on x hx,on z hz] at w
      exact congrArg Subtype.val (f.injective (u.injective w))
    · intro x hx
      rw [on x hx]
      exact (e _).property
    intro x hx z hz a
    rw [on x hx,on z hz]
    exact fun p => p.2 (f.toHom.map_adj a)
  obtain ⟨f⟩ := b
  exact Or.inr ⟨fun x => u (f x),(u.injective.comp f.injective).injOn,
    fun _ _ => (e _).property,fun _ _ _ _ a => (f.toHom.map_adj a).2⟩

#print axioms trim
#print axioms restore_red
#print axioms red_or_blue
end Bounds568
