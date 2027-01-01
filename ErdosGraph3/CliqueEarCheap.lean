import ErdosGraph3.CliqueEarFork

/-!
# Most vertices of an obstructed clique have small closed degree

If all closed degrees exceed 2n−2 then each root has at
least n−1 outside neighbours. When neither colour supplies
the pattern, all but at most one member have closed degree
at most 2n+1.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


def Cheap (C : SimpleGraph W) (S : Finset W) (n : ℕ) (v : W) :=
  #(ball C S v) ≤ 2*n+1

theorem Dry.many (h : Dry C S X b₀) (o : Blocked Cᶜ S #X b₀)
    (p : ∀ v ∈ X, #X-1 ≤ #(pool C S X v)) (w : 1 ≤ #X) :
    ∃ T ⊆ X, #X-1 ≤ #T ∧ ∀ v ∈ T, Cheap C S #X v := by
  cases b₀ with
  | true =>
    refine ⟨X,Subset.rfl,by omega,fun v i => ?_⟩
    have := o.max w (sub_pool _ _ _ _) (h.triangle i)
    have := ball_bound C S i
    unfold Cheap
    omega
  | false =>
    by_cases k : ∀ v ∈ X, Cheap C S #X v
    · exact ⟨X,Subset.rfl,by omega,k⟩
    push Not at k
    obtain ⟨x,i,t⟩ := k
    have a := card_erase_add_one i
    refine ⟨X.erase x,erase_subset _ _,by omega,fun v j => ?_⟩
    obtain ⟨e,l⟩ := mem_erase.mp j
    have := ball_bound C S i
    have := ball_bound C S l
    unfold Cheap at *
    by_contra z
    exact h.fork o p l i e (by omega) (by omega)

def fee (same : Bool) : ℕ := if same then 1 else 0

theorem Blocked.blue (h : Blocked C S #X b₀) (i : X ⊆ S)
    (c : C.IsClique (X : Set W)) (m : 3 ≤ #X)
    (p : ∀ v ∈ X, #X-1+fee b₀ ≤ #(pool C S X v)) :
    ∃ Y ⊆ S, Cᶜ.IsClique (Y : Set W) ∧ #Y = #X := by
  have b : ¬ Limited Cᶜ S (#X-1) := by
    cases b₀ with
    | false => exact switch h i c m p
    | true =>
      apply (h X i c le_rfl).smaller le_rfl (by omega)
      intro v j
      have a := p v j
      simp only [fee,if_true] at a
      omega
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ #X)] using block b

#print axioms Dry.many
#print axioms Blocked.blue
end Bounds545.Ear
