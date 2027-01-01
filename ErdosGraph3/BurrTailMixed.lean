import ErdosGraph3.BurrTailPivot

/-!
# One two-edge extension against a rooted forest

The larger core may have the exceptional vertex. A
low-degree pivot either removes the exceptional feature
or strictly decreases the smaller core. With neither
kind of pivot, the one-sided clique theorem applies.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


variable [Nonempty W]

theorem mixed (g : Missing n G A B C S) (h : Miss n H L M Cᶜ S)
    (o : #L ≤ #A) (r : reserve n (#A+#L) ≤ #S) (l : R #A #L ≤ #S)
    (e : #L = m) : False := by
  induction m using Nat.strong_induction_on generalizing S L M with
  | h m ih =>
    have b := h.large r
    have a := b.trans o
    by_cases w : Plenty C S (#A+#B)
    · by_cases z : Plenty Cᶜ S (#L+#M)
      · exact (g.thin w).one a (by omega) o l (h.no_core z)
      have f : Missing n G A B (Cᶜ)ᶜ S := by rwa [compl_compl]
      refine discharge h f a (by rwa [add_comm #L]) ?_ z
      rwa [exchange (by omega : 1 ≤ #L) (by omega : 1 ≤ #A)]
    obtain ⟨T,X,Y,d,p,q,u,y⟩ := slide g h a r l w
    exact ih #X (by omega) p q (d.le.trans o) u y rfl

lemma step (g : Missing n G A B C S) (h : Missing n H L M Cᶜ S)
    (a : 5 ≤ #A) (o : #L = #A) (r : reserve n (#A+#L) ≤ #S)
    (l : R #A #L ≤ #S) (p : ¬Plenty C S (#A+#B)) : False := by
  obtain ⟨v,i,q⟩ := g.low r p
  obtain ⟨X,d,t⟩ := h.next i
  have u := pay a (by omega : 5 ≤ #L) g.size r l q d
  exact mixed (g.restrict (fun _ z => (mem_near.mp z).1)) t (by omega) u.1 u.2 rfl

#print axioms mixed
#print axioms step
end Bounds545.Bridge
