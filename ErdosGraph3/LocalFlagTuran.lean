import ErdosGraph3.LocalFlagPieces

/-!
# Linear inequalities for the Turán threshold

Delete the closed neighbourhood of a minimum-degree vertex
in the complement and induct on the clique cap. Each integer
slope gives a linear supporting inequality for every set size.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

theorem turan (a : ℕ) (g : Limited G S d) :
    2*a*#S ≤ 2*#(edges Gᶜ S) + d*(a*(a+1)) := by
  induction d generalizing S with
  | zero => simp [g.empty]
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨x,i,w⟩ := exists_min_image S (deg Gᶜ S) h
    let T := near G S x
    let r := deg Gᶜ S x
    have t : T ⊆ S := filter_subset _ _
    have l : #T + 1 + r = #S := deg_add G i
    have b := ih (g.drop t i fun _ u => (mem_near.mp u).2)
    have v := piece t w
    rw [show #S-#T = r+1 by omega] at v
    linarith only [b,v,triangle a r,congrArg (2*a*·) l]

/-- Choosing a close to p/d gives the Turán threshold. -/
def Fits (p q d : ℕ) := ∃ a : ℕ, 2*q + d*(a*(a+1)) ≤ 2*a*p

lemma dense (v : Fits p q d) (g : Limited G S d) (t : A ⊆ S) (s : #A = p) :
    q ≤ #(edges Gᶜ A) := by
  obtain ⟨a,h⟩ := v
  have b := turan a (g.restrict t)
  rw [s] at b
  omega

theorem fit_add (d q : ℕ) : Fits (d+q) q d := ⟨1,by omega⟩

#print axioms turan
#print axioms dense
#print axioms fit_add
end Bounds667.Flags
