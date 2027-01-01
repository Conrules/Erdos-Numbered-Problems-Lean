import ErdosGraph3.RootedDescent

/-!
# Forcing two patterns with a polynomial reserve

If both colours have enough neighbours, an ordinary
Ramsey clique grows into a copy. Otherwise the low-degree
vertex gives a counterexample with one fewer core vertex.
This proves the assertion for arbitrary pairs of patterns.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}

theorem Bad.lower (v : Bad n i) : ∃ j < i, Bad n j := by
  obtain ⟨V,Z,W,w,G,H,C,A,B,L,M,S,e,g,h,r,l⟩ := v
  have a := g.large r
  have b := h.large r
  by_cases p : Plenty C S (#A+#B)
  · by_cases q : Plenty Cᶜ S (#L+#M)
    · have j : Avoid C S (#A-1) (#L-1) := ⟨g.no_core p,h.no_core q⟩
      have u := j.small
      rw [Nat.sub_add_cancel (by omega : 1 ≤ #A),Nat.sub_add_cancel (by omega : 1 ≤ #L)] at u
      exact (u.not_ge l).elim
    have t : Miss n G A B (Cᶜ)ᶜ S := by rwa [compl_compl]
    exact descend h t (by omega) r (by rwa [exchange (by omega : 1 ≤ #L) (by omega : 1 ≤ #A)]) q
  exact descend g h e r l p

theorem impossible (n i : ℕ) : ¬Bad n i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro f
    obtain ⟨j,t,w⟩ := f.lower
    exact ih j t w

theorem alternatives [Nonempty W] (g : Pattern G A B) (h : Pattern H L M)
    (p : #A ≤ n) (q : #L ≤ n) (r : reserve n (#A+#L) ≤ #S) (l : R #A #L ≤ #S) (C : SimpleGraph W) :
    Lands G (A ∪ B) C S ∨ Lands H (L ∪ M) Cᶜ S := by
  by_contra! f
  have u : Limited Cᶜ S (2*n) := by
    intro T t c
    by_contra! v
    have a := h.small
    exact f.2 (Lands.of_clique H t c ((card_union_le _ _).trans (by omega)))
  have v : Limited C S (2*n) := by
    intro T t c
    by_contra! z
    have a := g.small
    exact f.1 (Lands.of_clique G t c ((card_union_le _ _).trans (by omega)))
  exact impossible n (#A+#L) ⟨V,Z,W,inferInstance,G,H,C,A,B,L,M,S,rfl,
    ⟨g,p,f.1,u⟩,⟨h,q,f.2,by rwa [compl_compl]⟩,r,l⟩

#print axioms Bad.lower
#print axioms impossible
#print axioms alternatives
end Bounds545.Forest
