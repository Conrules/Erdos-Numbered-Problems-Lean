import ErdosGraph3.RigidTriangleGap

/-!
# Two successive opposite neighbours

If both coloured extensions fail at the diagonal Ramsey
threshold, every blue edge has red closed neighbourhoods
of combined size at least R(n,3). We measure their union.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


variable {α : Type} {H : SimpleGraph α} {L M : Finset α} {b₁ : Bool}

variable [Nonempty W]

theorem high (g : Failure n G A B C S b₀) (h : Failure n H L M Cᶜ S b₁)
    (k : #A = n) (m : #L = n) (p : 128 ≤ n) (r : RamseyGaps.diag n ≤ #S) :
    High C S n := by
  intro v j
  by_contra! u
  have c := complement C S v
  obtain ⟨D,d,l⟩ := h.next j
  have e := (reserve_le p).trans r
  rw [show n+n = #A+#D+1 by omega,reserve_step] at e
  refine mixed (g.restrict (fun _ i => (mem_near.mp i).1)) l
    (by omega) (by omega) ?_ rfl
  rw [d,k,m]
  have := Ear.power (by omega : 5 ≤ n)
  omega

theorem joint (g : Failure n G A B C S b₀) (h : Failure n H L M Cᶜ S b₁)
    (k : #A = n) (m : #L = n) (p : 128 ≤ n) (r : RamseyGaps.diag n ≤ #S)
    (i : v ∈ S) (j : w ∈ S) (a : Cᶜ.Adj v w) :
    R n 3 ≤ #(ball C S v ∪ ball C S w) := by
  by_contra! u
  let T := near Cᶜ (near Cᶜ S v) w
  have b : S ⊆ T ∪ (ball C S v ∪ ball C S w) := by
    intro x y
    by_cases l : Cᶜ.Adj v x
    · by_cases f : Cᶜ.Adj w x
      · exact mem_union_left _ (mem_near.mpr ⟨mem_near.mpr ⟨y,l⟩,f⟩)
      exact mem_union_right _ (mem_union_right _ (mem_ball.mpr ⟨y,f⟩))
    exact mem_union_right _ (mem_union_left _ (mem_ball.mpr ⟨y,l⟩))
  have c := (card_le_card b).trans (card_union_le _ _)
  obtain ⟨D,d,l⟩ := h.next i
  obtain ⟨x,Q,f⟩ := l.toPattern.tip (by omega)
  have y := card_erase_add_one f.mem
  have e := reserve_extra p
  rw [show n+n = #A+#(D.erase x)+1+1 by omega,reserve_step,reserve_step] at e
  have z := allowance p
  have o : reserve n (#A+#(D.erase x)) ≤ #T := by omega
  have t := l.peel f (mem_near.mpr ⟨j,a⟩) o
  have s : T ⊆ S := fun _ i => (mem_near.mp (mem_near.mp i).1).1
  refine mixed (g.restrict s) t (by omega) o ?_ rfl
  rw [k,show #(D.erase x) = n-2 by omega]
  omega

#print axioms high
#print axioms joint
end Bounds545.Rigid
