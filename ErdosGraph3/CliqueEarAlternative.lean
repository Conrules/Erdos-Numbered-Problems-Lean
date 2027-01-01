import ErdosGraph3.CliqueEarOpposite

/-!
# Forcing two attachments at the diagonal size

The diagonal Ramsey number suffices for a three-edge
path between distinct core vertices. An attached triangle
uses at most one further vertex. The stronger bound holds
also for triangles if the one-sided gap is at least 2n−1.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


lemma has_either (p : 1 ≤ n) (r : RamseyGaps.diag n ≤ #S) (C : SimpleGraph W) :
    Has C S n ∨ Has Cᶜ S n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact diagonal_block (k := a) r C

lemma Model.limited [Nonempty W] (g : Model G A B b₀) (k : #A = n)
    (p : ¬Lands G (A ∪ B) C S) : Limited C S (2*n) := by
  intro T i c
  by_contra! h
  have a := g.small
  exact p (Lands.of_clique G i c ((card_union_le _ _).trans (by omega)))

theorem alternatives [Nonempty W] (g : Model G A B b₀) (h : Model H L M b₀)
    (k : #A = n) (m : #L = n) (p : 128 ≤ n) (r : RamseyGaps.diag n ≤ #S)
    (o : R n (n-1) + (2*n-2) + fee b₀ ≤ #S) (C : SimpleGraph W) :
    Lands G (A ∪ B) C S ∨ Lands H (L ∪ M) Cᶜ S := by
  by_contra w
  obtain ⟨x,y⟩ := not_or.mp w
  have a : Failure n G A B C S b₀ := ⟨g,k.le,x,h.limited m y⟩
  have b : Failure n H L M Cᶜ S b₀ := ⟨h,m.le,y,by rw [compl_compl];exact g.limited k x⟩
  have u := pressure a b k m p r o
  have v := pressure b (by rwa [compl_compl] : Failure n G A B (Cᶜ)ᶜ S b₀) m k p r o
  have d := opposite a b k m p r u.high v.high
  rcases has_either (by omega : 1 ≤ n) r C with e|e
  · exact d e (e.opposite (obstruct a k p r u.high) u (by omega))
  have f := e.opposite (obstruct b m p r v.high) v (by omega)
  rw [compl_compl] at f
  exact d f e

lemma power (p : 5 ≤ n) : R n (n-1) + (2*n-2) ≤ RamseyGaps.diag n := by
  have h := RamseyGaps.Clone.step p (by omega : 2 ≤ n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact h

#print axioms has_either
#print axioms Model.limited
#print axioms alternatives
#print axioms power
end Bounds545.Ear
