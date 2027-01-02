import ErdosGraph3.StarDefectPaths

/-!
# Endpoints of paths away from the two links

Consider a vertex through opposite i and j. A neighbour still
touching i or its mate stays away from the two links. The two
matching partners are the only possible new endpoints.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x y z w a b : V}

namespace Pairing
variable (h : Pairing G)

variable {i j k l : L G x}

lemma outward (o : h.Opp i j) (u : h.Through i j w) (a : G.Adj w z)
    (b : G.Adj i.val z ∨ G.Adj (h.t i.val) z) : h.Away x z := by
  constructor
  · intro e
    have f := h.thin (h.off u) e a i.2 u.1.symm
    subst z
    exact b.elim (fun r => r.ne rfl) (fun r => h.loose _ r.symm)
  intro e
  have f := h.thin (h.not_root u) e a (h.move j.2) u.2.symm
  subst z
  rcases b with r|r
  · exact o.neg (h.neg_iff.mp (h.swap r))
  exact o.pos (h.pos_iff.mp (by simpa only [h.invol i.val,h.invol j.val] using h.move r))

lemma endpoint (d : h.Away x w) (a : G.Adj w z) (b : G.Adj i.val z) :
    ∃ k : L G x, h.Through i k z := by
  have e : h.t x ≠ z := fun f => d.2 (f.symm ▸ a.symm)
  have f : h.t (h.t x) ≠ z := by
    rw [h.invol x]
    exact fun g => d.1 (g.symm ▸ a.symm)
  obtain ⟨q,r,s⟩ := h.common e f
  refine ⟨⟨h.t q,(h.swap r.symm).symm⟩,b,?_⟩
  simpa only [h.invol q] using s.symm

lemma options [Fintype (L G x)] (sz : Fintype.card (L G x) = 6)
    (o : h.Opp i j) (u : h.Through i k z) (d : h.Away x z) (e : k ≠ j) :
    h.p i = k ∨ h.s i = k := by
  by_contra! bad
  obtain ⟨f,g⟩ := (h.away_iff u).mp d
  exact e (h.opposite sz ⟨h.distinct u,bad.1,bad.2,f,g⟩ o)

lemma remote (d : h.Away x w) (i : L G x) :
    w ≠ i.val ∧ w ≠ h.t i.val :=
  ⟨fun e => d.1 (e.symm ▸ i.2),fun e => d.2 (e.symm ▸ h.move i.2)⟩
end Pairing
#print axioms Pairing.outward
#print axioms Pairing.endpoint
#print axioms Pairing.options
end Bounds552.Defect
