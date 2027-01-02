import ErdosGraph3.StarCubicSparse

/-!
# A triangle and an edge in two defect neighbourhoods

If the centres are adjacent, the two neighbourhoods must
intersect. Otherwise transport of an edge to a triangle
forces its images to coincide. The remaining two members
then force a second common neighbour.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


def Active (G : SimpleGraph V) (x : V) : Prop :=
  ∃ u v, (gap G).Adj x u ∧ (gap G).Adj x v ∧ G.Adj u v

def Full (G : SimpleGraph V) (x : V) : Prop :=
  ∀ u v, (gap G).Adj x u → (gap G).Adj x v → u ≠ v → G.Adj u v

def actives (G : SimpleGraph V) := univ.filter (Active G)
def fulls (G : SimpleGraph V) := univ.filter (Full G)

namespace EvenDegree
variable (h : Near G m 3)
include h

lemma meeting (p : Full G x) (q : Active G y) (e : G.Adj x y) :
    ∃ z, (gap G).Adj x z ∧ (gap G).Adj y z := by
  by_contra! n
  have dis {a u : V} (i : (gap G).Adj x a) (j : (gap G).Adj y u) :
      a ≠ u := fun f => n a i (f.symm ▸ j)
  obtain ⟨u,v,i,j,t⟩ := q
  obtain ⟨a,l,f⟩ := h.switch e i
  obtain ⟨b,r,g⟩ := h.switch e j
  have ab : a = b := by
    by_contra w
    exact (dis r i) (h.thin (dis l j) (p a b l r w) g f.symm t.symm)
  subst b
  let S := ((gap G).neighborFinset x).erase a
  have sz : 1 < #S := by
    unfold S
    rw [card_erase_of_mem (((gap G).mem_neighborFinset _ _).mpr l),
      card_neighborFinset_eq_degree,h.missing]
    decide
  obtain ⟨b,bx,c,cx,d⟩ := one_lt_card.mp sz
  simp only [S,mem_erase,mem_neighborFinset] at bx cx
  obtain ⟨s,is',bs⟩ := h.switch e.symm bx.2
  obtain ⟨w,iw,cw⟩ := h.switch e.symm cx.2
  have bc := p b c bx.2 cx.2 d
  have ba := p b a bx.2 l bx.1
  have ca := p c a cx.2 l cx.1
  have su : s ≠ u := by
    rintro rfl
    exact dis cx.2 is' (h.thin bx.1 bc ca.symm bs f.symm)
  have sv : s ≠ v := by
    rintro rfl
    exact dis cx.2 is' (h.thin bx.1 bc ca.symm bs g.symm)
  have wu : w ≠ u := by
    rintro rfl
    exact dis bx.2 iw (h.thin cx.1 bc.symm ba.symm cw f.symm)
  have wv : w ≠ v := by
    rintro rfl
    exact dis bx.2 iw (h.thin cx.1 bc.symm ba.symm cw g.symm)
  have k : #((((gap G).neighborFinset y).erase u).erase v) = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨t.ne.symm,((gap G).mem_neighborFinset _ _).mpr j⟩),
      card_erase_of_mem (((gap G).mem_neighborFinset _ _).mpr i),
      card_neighborFinset_eq_degree,h.missing]
  have sw : s = w := card_le_one_iff.mp k.le (by simp [su,sv,is']) (by simp [wu,wv,iw])
  subst w
  exact dis l is' (h.thin d ba ca bs cw)

end EvenDegree
#print axioms EvenDegree.meeting
end Bounds552.Cubic
