import ErdosGraph3.RigidTriangleBlocks
import Mathlib.Combinatorics.Hall.Finite

/-!
# Perfect matchings in both colours

Hall's theorem shows that each colour admits a perfect
matching between the two differences. In particular the
two matchings are disjoint.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


def Perfect (C : SimpleGraph W) (X Y : Finset W) : Prop :=
  ∃ f : X ≃ Y, ∀ x : X, C.Adj x (f x)

lemma matching (k : #X = #Y) (p : ∀ T ⊆ X, ∀ U ⊆ Y, #X < #T+#U →
    ∃ v ∈ T, ∃ w ∈ U, C.Adj v w) : Perfect C X Y := by
  let L (x : X) := near C Y x
  have hall (J : Finset X) : #J ≤ #(J.biUnion L) := by
    by_contra! u
    let e : X ↪ W := Function.Embedding.subtype _
    have i : J.map e ⊆ X := by
      intro v j
      obtain ⟨x,t,rfl⟩ := mem_map.mp j
      exact x.property
    have l := card_sdiff_add_card_inter Y (J.biUnion L)
    have w := card_le_card (inter_subset_right : Y ∩ J.biUnion L ⊆ J.biUnion L)
    obtain ⟨v,j,q,b,d⟩ := p _ i _ (sdiff_subset : Y \ J.biUnion L ⊆ Y)
      (by rw [card_map];omega)
    obtain ⟨x,t,rfl⟩ := mem_map.mp j
    exact (mem_sdiff.mp b).2 (mem_biUnion.mpr
      ⟨x,t,mem_near.mpr ⟨(mem_sdiff.mp b).1,d⟩⟩)
  obtain ⟨f,a,b⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let g : X → Y := fun x => ⟨f x,(mem_near.mp (b x)).1⟩
  have z : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_coe,Fintype.card_coe]
    exact ⟨fun _ _ e => a (congrArg Subtype.val e),k⟩
  exact ⟨Equiv.ofBijective g z,fun x => (mem_near.mp (b x)).2⟩

theorem State.matchings (s : State C S n)
    (y : Transversal C (S \ low C S n) n Y)
    (z : Transversal C (S \ low C S n) n Z) :
    Perfect C (Y \ Z) (Z \ Y) ∧ Perfect Cᶜ (Y \ Z) (Z \ Y) := by
  have k : #(Y \ Z) = #(Z \ Y) := by
    have i := card_sdiff_add_card_inter Y Z
    have j := card_sdiff_add_card_inter Z Y
    rw [inter_comm] at j
    have := y.size
    have := z.size
    omega
  exact ⟨matching k (fun _ i _ j p => (s.rectangle y z i j p).1),
    matching k (fun _ i _ j p => (s.rectangle y z i j p).2)⟩

#print axioms matching
#print axioms State.matchings
end Bounds545.Rigid
