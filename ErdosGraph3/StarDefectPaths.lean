import ErdosGraph3.StarDefectOpposite

/-!
# Two-step paths between opposite sides of a link

A vertex through i and j is the unique common neighbour of
i and the mate of j. It lies away from both links precisely
when neither of the two alternating two-step walks in the
link takes i to j.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x y z w a b : V}

namespace Pairing
variable (h : Pairing G)

variable {i j k l : L G x}

def Through (i j : L G x) (z : V) : Prop :=
  G.Adj i.val z ∧ G.Adj (h.t j.val) z

def Away (x z : V) : Prop := ¬ G.Adj x z ∧ ¬ G.Adj (h.t x) z

lemma through (e : i ≠ j) : ∃ z, h.Through i j z :=
  h.common (h.disjoint i j) (h.invol.injective.ne (mt Subtype.ext e))

lemma unique (u : h.Through i j z) (v : h.Through i j w) : z = w :=
  h.thin (h.disjoint i j) u.1 u.2 v.1 v.2

lemma reverse (u : h.Through i j z) : h.Through j i (h.t z) :=
  ⟨(h.swap u.2.symm).symm,h.move u.1⟩

lemma distinct (u : h.Through i j z) : i ≠ j := by
  rintro rfl
  exact h.apart u.1 u.2

lemma off (u : h.Through i j z) : x ≠ z :=
  fun e => h.apart j.2.symm (e.symm ▸ u.2)

lemma not_root (u : h.Through i j z) : h.t x ≠ z :=
  fun e => h.apart i.2 (e.symm ▸ u.1.symm)

lemma flip_away (d : h.Away x z) : h.Away x (h.t z) :=
  ⟨fun a => d.2 (h.swap a),fun a => d.1 (by simpa only [h.invol x,h.invol z] using h.move a)⟩

lemma first (u : h.Through i j z) : G.Adj x z ↔ h.s (h.p i) = j := by
  constructor
  · intro a
    let k : L G x := ⟨z,a⟩
    have f : h.p i = k := h.pos_iff.mp u.1
    have g : h.s j = k := h.neg_iff.mp u.2
    rw [f,← g,h.ss]
  · intro e
    have r : h.s j = h.p i := by rw [← e,h.ss]
    have t := h.unique u (w := (h.p i).val) ⟨h.positive i,h.neg_iff.mpr r⟩
    rw [t]
    exact (h.p i).2

lemma away_iff (u : h.Through i j z) :
    h.Away x z ↔ h.s (h.p i) ≠ j ∧ h.p (h.s i) ≠ j := by
  have c : G.Adj (h.t x) z ↔ G.Adj x (h.t z) :=
    ⟨fun a => (h.swap a.symm).symm,h.swap⟩
  have e : h.s (h.p j) = i ↔ h.p (h.s i) = j := by
    constructor
    · intro e
      rw [← e,h.ss,h.pp]
    intro e
    rw [← e,h.pp,h.ss]
  rw [Away,h.first u,c,h.first (h.reverse u),e]

lemma distant (u : h.Through i j z) (o : h.Opp i j) : h.Away x z :=
  (h.away_iff u).mpr ⟨o.sp,o.ps⟩
end Pairing
#print axioms Pairing.through
#print axioms Pairing.away_iff
#print axioms Pairing.distant
end Bounds552.Defect
