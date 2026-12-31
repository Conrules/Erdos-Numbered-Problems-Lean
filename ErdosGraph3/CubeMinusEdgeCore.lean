import ErdosGraph3.CubeMinusEdgeArms
import ErdosGraph3.CubeMinusEdgeIncidences

/-!
# The minimum-degree-two part of a link

At a vertex a of degree at least three, choose three
neighbours and a continuation from each. If the three
continuations agree there is a complete two-by-three block.
Two distinct continuations give a path on five vertices.
Extending at an end either finds the sixth vertex or forces
a complete block in the reverse orientation.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

lemma alternative (h : 2 ≤ #(into G a B)) (u : V) :
    ∃ w ∈ B, G.Adj a w ∧ w ≠ u := by
  obtain ⟨w,p,r⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u} : Finset V) < #(into G a B) by rw [card_singleton]; omega)
  exact ⟨w,(mem_into.mp p).2,(mem_into.mp p).1,fun e => r (mem_singleton.mpr e)⟩

lemma Arms.branches (h : Arms G x y A B) (no : ¬cutCube ⊑ G)
    (deg : ∀ p ∈ A, 2 ≤ #(into G p B))
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b) (ac : a ≠ c)
    (hu : u ∈ B) (hv : v ∈ B) (uv : u ≠ v) (au : G.Adj a u)
    (av : G.Adj a v) (bu : G.Adj b u) (cv : G.Adj c v) : b = c := by
  by_contra bc
  obtain ⟨w,hw,cw,wv⟩ := alternative (deg c hc) v
  by_cases wu : w = u
  · subst w
    obtain ⟨r,hr,br,ru⟩ := alternative (deg b hb) u
    by_cases rv : r = v
    · subst r
      exact h.flip.no_block hu hv uv ha hb hc ab ac bc
        au.symm bu.symm cw.symm av.symm br.symm cv.symm
    exact no (h.path hc ha hb ac.symm (Ne.symm bc) ab hv hu hr uv.symm (Ne.symm rv) ru.symm
      cv av au bu br)
  exact no (h.path hb ha hc ab.symm bc ac hu hv hw uv (Ne.symm wu) wv.symm bu au av cv cw)

theorem Arms.two (h : Arms G x y A B) (no : ¬cutCube ⊑ G)
    (l : ∀ p ∈ A, 2 ≤ #(into G p B)) (r : ∀ p ∈ B, 2 ≤ #(into G p A))
    (a : V) (ha : a ∈ A) : #(into G a B) ≤ 2 := by
  by_contra! big
  obtain ⟨u,v,w,pu,pv,pw,uv,uw,vw⟩ := two_lt_card_iff.mp big
  obtain ⟨au,hu⟩ := mem_into.mp pu
  obtain ⟨av,hv⟩ := mem_into.mp pv
  obtain ⟨aw,hw⟩ := mem_into.mp pw
  obtain ⟨b,hb,ub,ba⟩ := alternative (r u hu) a
  obtain ⟨c,hc,vc,ca⟩ := alternative (r v hv) a
  obtain ⟨d,hd,wd,da⟩ := alternative (r w hw) a
  have bc := h.branches no l ha hb hc ba.symm ca.symm hu hv uv au av ub.symm vc.symm
  have bd := h.branches no l ha hb hd ba.symm da.symm hu hw uw au aw ub.symm wd.symm
  subst c
  subst d
  exact h.no_block ha hb ba.symm hu hv hw uv uw vw au av aw ub.symm vc.symm wd.symm

#print axioms Arms.branches
#print axioms Arms.two
end Bounds766.EdgeCube
