import ErdosGraph3.CliqueEarDry

/-!
# Outside neighbours of clique vertices

If no ear is available, different roots give sets with
all possible blue crossings. For a triangle the outside
neighbours of one root already form a blue clique.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


def pool (C : SimpleGraph W) (S X : Finset W) (v : W) := near C (S \ X) v

lemma mem_pool : w ∈ pool C S X v ↔ w ∈ S \ X ∧ C.Adj v w := mem_near

lemma sub_pool (C : SimpleGraph W) (S X : Finset W) (v : W) :
    pool C S X v ⊆ S := fun _ i => (mem_sdiff.mp (mem_pool.mp i).1).1

lemma ball_bound (C : SimpleGraph W) (S : Finset W) (i : v ∈ X) :
    #(ball C S v) ≤ #X + #(pool C S X v) := by
  refine (card_le_card ?_).trans (card_union_le X (pool C S X v))
  intro y j
  obtain ⟨k,l⟩ := mem_ball.mp j
  by_cases e : y ∈ X
  · exact mem_union_left _ e
  refine mem_union_right _ (mem_pool.mpr ⟨mem_sdiff.mpr ⟨k,e⟩,?_⟩)
  by_contra t
  exact l ⟨fun z => e (z ▸ i),t⟩

lemma Dry.cross (h : Dry C S X false) (a : v₁ ∈ X) (b : v₂ ∈ X)
    (k : v₁ ≠ v₂) (i : p₁ ∈ pool C S X v₁) (j : p₂ ∈ pool C S X v₂)
    (e : p₁ ≠ p₂) : Cᶜ.Adj p₁ p₂ := by
  obtain ⟨u,m⟩ := mem_pool.mp i
  obtain ⟨v,r⟩ := mem_pool.mp j
  exact ⟨e,h v₁ a v₂ b (iff_of_false k (by decide)) _ u _ v m r⟩

lemma Dry.triangle (h : Dry C S X true) (a : v ∈ X) :
    Cᶜ.IsClique (↑(pool C S X v) : Set W) := by
  intro x i y j e
  obtain ⟨u,m⟩ := mem_pool.mp i
  obtain ⟨t,r⟩ := mem_pool.mp j
  exact ⟨e,h v a v a (by simp) _ u _ t m r⟩

def Reps (C : SimpleGraph W) (S X Y T : Finset W) :=
  ∀ w ∈ T, ∃ v ∈ Y, w ∈ pool C S X v

lemma Reps.sub (u : Reps C S X Y T) : T ⊆ S := by
  intro w j
  obtain ⟨v,_,t⟩ := u w j
  exact sub_pool _ _ _ _ t

lemma Reps.more (u : Reps C S X Y T) (h : Dry C S X false)
    (m : Y ⊆ X) (a : v ∈ X) (b : v ∉ Y) (l : w ∈ pool C S X v)
    (p : w ∉ T) : ∀ z ∈ T, Cᶜ.Adj w z := by
  intro z i
  obtain ⟨y,j,t⟩ := u z i
  exact h.cross a (m j) (fun e => b (e.symm ▸ j)) l t (fun e => p (e.symm ▸ i))

#print axioms ball_bound
#print axioms Dry.cross
#print axioms Dry.triangle
#print axioms Reps.sub
#print axioms Reps.more
end Bounds545.Ear
