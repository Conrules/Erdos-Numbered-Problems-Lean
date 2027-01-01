import ErdosGraph3.RootedAvailable
import ErdosGraph3.RootedBranch

/-!
# Putting back the pivot and its trees

Embed the smaller pattern in a neighbourhood, then
place the detached forest on unused vertices of that
neighbourhood. The pivot can now serve as the root
for the entire forest, regardless of its depth.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {k m n f a b d h r t N : ℕ} {e : V → W}

lemma Tip.append [Nonempty W] (h : Tip G A B x Q) (g : Pattern G A B)
    (u : Limited Cᶜ T m) (z : #A+#B+(m+1)*#B ≤ #T)
    (b : Lands G (A.erase x ∪ (B \ Q)) C T) :
    Lands G (A.erase x ∪ (B \ Q) ∪ Q) C T := by
  let D := A.erase x ∪ (B \ Q)
  obtain ⟨e,f⟩ := b
  let J := D.image e
  have i : J ⊆ T := by
    intro v l
    obtain ⟨y,j,rfl⟩ := mem_image.mp l
    exact f.maps _ j
  have j : #J ≤ #A+#B := card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_le_card (erase_subset _ _)) (card_le_card sdiff_subset)))
  have q : (m+1)*#Q ≤ #(T \ J) := by
    have z' := Nat.mul_le_mul_left (m+1) (card_le_card h.sub)
    have c := card_sdiff_add_card_eq_card i
    omega
  have dis : Disjoint D Q := by
    rw [show D = A.erase x ∪ (B \ Q) from rfl,disjoint_union_left]
    exact ⟨(g.apart.mono_left (erase_subset _ _)).mono_right h.sub,sdiff_disjoint⟩
  obtain ⟨d,p⟩ := detached (g.grows.mono (empty_subset _) h.sub) (u.restrict sdiff_subset) q
  have w : Places G D C J e := ⟨fun _ a => mem_image_of_mem _ a,f.inj,f.edges⟩
  exact w.join p dis sdiff_disjoint.symm i sdiff_subset
    (fun _ a _ c l => (h.free _ a _ c l).elim)

theorem Tip.lift [Nonempty W] (h : Tip G A B x Q) (g : Pattern G A B)
    (u : Limited Cᶜ S m) (i : v ∈ S) (z : #A+#B+(m+1)*#B ≤ #(near C S v))
    (b : Lands G (A.erase x ∪ (B \ Q)) C (near C S v)) : Lands G (A ∪ B) C S := by
  have a : near C S v ⊆ S := filter_subset _ _
  obtain ⟨e,f⟩ := h.append g (u.restrict a) z b
  rw [←h.join]
  apply Lands.insert f _ _ a i
  · exact fun y j _ => (mem_near.mp (f.maps y j)).2
  · rw [union_assoc,sdiff_union_of_subset h.sub]
    simp [show x ∉ B from fun l => disjoint_left.mp g.apart h.mem l]
  exact fun l => C.irrefl (mem_near.mp l).2

#print axioms Tip.append
#print axioms Tip.lift
end Bounds545.Forest
