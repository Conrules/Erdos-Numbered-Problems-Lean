import ErdosGraph3.SquaresSum

/-!
# Three squares arranged around a common vertex

The four neighbours of vertex 0 form a path after three
subdivision vertices have been inserted. To find this graph
it suffices to start with a square and extend the two edges
incident to its specified centre using disjoint new vertices.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

def fan : SimpleGraph (Fin 8) :=
  edge 0 1 ⊔ edge 0 2 ⊔ edge 0 3 ⊔ edge 0 4 ⊔ edge 1 5 ⊔
    edge 2 5 ⊔ edge 2 6 ⊔ edge 3 6 ⊔ edge 3 7 ⊔ edge 4 7

lemma fan_size : fan.edgeSet.ncard = 10 := by
  let E : Finset (Sym2 (Fin 8)) :=
    {s(0,1),s(0,2),s(0,3),s(0,4),s(1,5),s(2,5),s(2,6),s(3,6),s(3,7),s(4,7)}
  have h : fan.edgeSet = (E : Set (Sym2 (Fin 8))) := by
    simp only [fan,edgeSet_sup]
    repeat rw [edgeSet_edge_of_ne (by decide)]
    ext e
    simp only [Set.mem_union,Set.mem_singleton_iff,mem_coe,E,mem_insert,mem_singleton]
    tauto
  rw [h,Set.ncard_coe_finset]
  decide

structure Bar (G : SimpleGraph V) (x y z u : V) : Prop where
  xy : G.Adj x y
  xz : G.Adj x z
  yz : y ≠ z
  ux : u ≠ x
  yu : G.Adj y u
  zu : G.Adj z u

structure Wing (G : SimpleGraph V) (x y a b : V) (S : Finset V) : Prop where
  xa : G.Adj x a
  yb : G.Adj y b
  ab : G.Adj a b
  freshA : a ∉ S
  freshB : b ∉ S

def Fresh (G : SimpleGraph V) (x y : V) (S : Finset V) : Prop :=
  ∃ a b, Wing G x y a b S

omit [Fintype V] in
lemma Wing.weaken (p : Wing G x y a b S) (h : R ⊆ S) : Wing G x y a b R :=
  ⟨p.xa,p.yb,p.ab,fun e => p.freshA (h e),fun e => p.freshB (h e)⟩

omit [Fintype V] in
lemma Bar.flip (p : Bar G x y z u) : Bar G x z y u :=
  ⟨p.xz,p.xy,p.yz.symm,p.ux,p.zu,p.yu⟩

omit [Fintype V] in
theorem copy (p : Bar G x y z u)
    (l : Wing G x y a b {x,y,z,u}) (r : Wing G x z c d {a,b,x,y,z,u}) : fan ⊑ G := by
  obtain ⟨xa,yb,ab,ha,hb⟩ := l
  obtain ⟨xc,zd,cd,hc,hd⟩ := r
  let f : Fin 8 → V := ![x,a,y,z,c,b,u,d]
  have inj : Function.Injective f := by
    have xy := p.xy.ne
    have xz := p.xz.ne
    have yz := p.yz
    have ux := p.ux
    have yu := p.yu.ne
    have zu := p.zu.ne
    have r := ab.ne
    have t := cd.ne
    simp only [mem_insert,mem_singleton,not_or] at ha hb hc hd
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,inj⟩,?_⟩
  simp only [fan,sup_le_iff,edge_le_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨.inr xa,.inr p.xy⟩,.inr p.xz⟩,.inr xc⟩,.inr ab⟩,.inr yb⟩,.inr p.yu⟩,.inr p.zu⟩,.inr zd⟩,.inr cd⟩

#print axioms fan_size
#print axioms copy
end Bounds766.Fan
