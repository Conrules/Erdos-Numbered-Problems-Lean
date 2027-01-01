import ErdosGraph3.CliqueEarRemove
import ErdosGraph3.CliqueEarPick

/-!
# One ear against a smaller forest pattern

The larger core can have a triangle or a path with
ends in the core. Low degrees allow a reduction. When
degrees are high, an obstructed clique forces the
smaller opposite clique by choosing outside neighbours.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


variable [Nonempty W]

theorem mixed (g : Failure n G A B C S b₀) (h : Miss n H L M Cᶜ S)
    (o : #L < #A) (r : reserve n (#A+#L) ≤ #S) (l : R #A #L ≤ #S)
    (e : #L = m) : False := by
  induction m using Nat.strong_induction_on generalizing S L M with
  | h m ih =>
    have b := h.large r
    have a := b.trans o.le
    by_cases w : High C S #A
    · by_cases z : Plenty Cᶜ S (#L+#M)
      · obtain ⟨X,i,c,s⟩ := Bridge.red (by omega) (by omega) l (h.no_core z)
        have j := g.dry (g.plenty r w) i c s.ge
        rw [←s] at w
        exact j.smaller (by omega : #L ≤ #X) (by omega)
          (fun v t => (by omega : #L ≤ #X-1).trans (w.large i v t)) (h.no_core z)
      obtain ⟨v,i,q⟩ := h.low r z
      obtain ⟨D,k,t⟩ := g.next i
      have u := Bridge.pay b a h.size (by rwa [add_comm #L] : reserve n (#L+#A) ≤ #S)
        (by rwa [exchange (by omega : 1 ≤ #L) (by omega : 1 ≤ #A)] : R #L #A ≤ #S) q k
      rw [compl_compl,add_comm #L,exchange (by omega : 1 ≤ #L) (by omega : 1 ≤ #D)] at u
      exact impossible n (#D+#L) ⟨V,Z,W,inferInstance,G,H,C,D,B,L,M,near C S v,rfl,
        t,h.restrict (filter_subset _ _),u⟩
    unfold High at w
    push Not at w
    obtain ⟨v,i,q⟩ := w
    obtain ⟨x,Q,t⟩ := h.toPattern.tip (by omega)
    have d := card_erase_add_one t.mem
    have u := Bridge.pay a b g.size r l q (by omega : #(L.erase x) = #L-1)
    exact ih #(L.erase x) (by omega) (g.restrict (fun _ j => (mem_near.mp j).1))
      (h.peel t i u.1) (by omega) u.1 u.2 rfl

#print axioms mixed
end Bounds545.Ear
