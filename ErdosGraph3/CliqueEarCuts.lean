import ErdosGraph3.CliqueEarRemove
import ErdosGraph3.CliqueEarOverlap

/-!
# Removing two opposite pivots at once

A loss of at most 4n−6 vertices is covered by the
formalized linear lower bound for the diagonal gap.
The same loss leaves enough room for the polynomial
reserve of the two smaller forest patterns.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


variable {b₁ : Bool}

lemma cuts (C : SimpleGraph W) (S : Finset W) (x y : W)
    (a : Cheap C S n x) (b : Cheap Cᶜ S n y)
    (e : 8 ≤ #(ball C S x ∩ ball Cᶜ S y)) :
    ∃ T ⊆ near C S y, T ⊆ near Cᶜ S x ∧ #S ≤ #T + (4*n-6) := by
  let U := ball C S x ∪ ball Cᶜ S y
  have f := card_union_add_card_inter (ball C S x) (ball Cᶜ S y)
  have p : #U ≤ 4*n-6 := by
    unfold Cheap at *
    unfold U
    omega
  have l : U ⊆ S := union_subset (fun _ k => (mem_ball.mp k).1)
    (fun _ k => (mem_ball.mp k).1)
  have w := card_sdiff_add_card_eq_card l
  refine ⟨S \ U,?_,?_,by omega⟩
  · intro v j
    obtain ⟨d,z⟩ := mem_sdiff.mp j
    apply mem_near.mpr
    refine ⟨d,?_⟩
    by_contra t
    exact z (mem_union_right _ (mem_ball.mpr ⟨d,by rwa [compl_compl]⟩))
  intro v j
  obtain ⟨d,z⟩ := mem_sdiff.mp j
  exact mem_near.mpr ⟨d,by
    by_contra t
    exact z (mem_union_left _ (mem_ball.mpr ⟨d,t⟩))⟩

lemma allowance (p : 128 ≤ n) (r : RamseyGaps.diag n ≤ #S)
    (t : #S ≤ #T + (4*n-6)) :
    reserve n (n-1+(n-1)) ≤ #T ∧ R (n-1) (n-1) ≤ #T := by
  have l := (reserve_le p).trans r
  rw [show n+n = n-1+(n-1)+1+1 by omega,reserve_step,reserve_step] at l
  have a := RamseyGaps.Clone.diagonal (by omega : 5 ≤ n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at a
  unfold RamseyGaps.diag at a r
  omega

theorem pair_cut [Nonempty W] (g : Failure n G A B C S b₀) (h : Failure n H L M Cᶜ S b₁)
    (k : #A = n) (m : #L = n) (p : 128 ≤ n) (r : RamseyGaps.diag n ≤ #S)
    (i : v ∈ S) (j : w ∈ S) (a : Cheap C S n v) (b : Cheap Cᶜ S n w)
    (e : 8 ≤ #(ball C S v ∩ ball Cᶜ S w)) : False := by
  obtain ⟨D,d,l⟩ := g.next j
  obtain ⟨Q,q,z⟩ := h.next i
  obtain ⟨T,u,y,t⟩ := cuts C S v w a b e
  have o := allowance p r t
  refine impossible n (#D+#Q) ⟨V,Z,W,inferInstance,G,H,C,D,B,Q,M,T,rfl,
    l.restrict u,z.restrict y,?_⟩
  rwa [d,q,k,m]

#print axioms cuts
#print axioms allowance
#print axioms pair_cut
end Bounds545.Ear
