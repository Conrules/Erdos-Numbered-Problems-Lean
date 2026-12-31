import ErdosGraph3.CubeMinusEdgeExceptions

/-!
# Two disjoint shores with all exceptional vertices removed

A link is the bipartite graph between two chosen sets of
neighbours of distinct vertices x,y. In the disjoint part
that remains after removing the exceptions it has neither
a path on six vertices nor a complete two-by-three graph.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

structure Arms (G : SimpleGraph V) (x y : V) (A B : Finset V) : Prop where
  xy : x ≠ y
  left : ∀ a ∈ A, G.Adj x a
  right : ∀ u ∈ B, G.Adj y u
  xa : x ∉ B
  yb : y ∉ A
  sep : Disjoint A B
  goodL : ∀ a ∈ A, a ∉ bad G y x
  goodR : ∀ u ∈ B, u ∉ bad G x y

lemma Arms.flip (h : Arms G x y A B) : Arms G y x B A :=
  ⟨h.xy.symm,h.right,h.left,h.yb,h.xa,h.sep.symm,h.goodR,h.goodL⟩

lemma Arms.subsets (h : Arms G x y A B) (s : S ⊆ A) (t : T ⊆ B) :
    Arms G x y S T :=
  ⟨h.xy,fun a e => h.left a (s e),fun b e => h.right b (t e),
    fun f => h.xa (t f),fun f => h.yb (s f),Disjoint.mono s t h.sep,
    fun a e => h.goodL a (s e),fun b e => h.goodR b (t e)⟩

lemma Arms.cross (h : Arms G x y A B) (ha : a ∈ A) (hu : u ∈ B) : a ≠ u :=
  fun e => disjoint_left.mp h.sep ha (e.symm ▸ hu)

lemma Arms.no_block (h : Arms G x y A B)
    (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (au : G.Adj a u) (av : G.Adj a v) (aw : G.Adj a w)
    (bu : G.Adj b u) (bv : G.Adj b v) (bw : G.Adj b w) : False :=
  h.goodR _ hu (mem_bad.mpr ⟨a,b,v,w,h.xy,ne_of_mem_of_not_mem ha h.yb |>.symm,
    ne_of_mem_of_not_mem hb h.yb |>.symm,ab,ne_of_mem_of_not_mem hu h.xa |>.symm,
    ne_of_mem_of_not_mem hv h.xa |>.symm,ne_of_mem_of_not_mem hw h.xa |>.symm,uv,uw,vw,
    h.left _ ha,h.left _ hb,h.right _ hu,h.right _ hv,h.right _ hw,au,av,aw,bu,bv,bw⟩)

theorem Arms.path (h : Arms G x y A B)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (au : G.Adj a u) (bu : G.Adj b u) (bv : G.Adj b v)
    (cv : G.Adj c v) (cw : G.Adj c w) : cutCube ⊑ G :=
  copy (ne_of_mem_of_not_mem ha h.yb).symm (ne_of_mem_of_not_mem hb h.yb).symm
    (ne_of_mem_of_not_mem hc h.yb).symm ab ac bc
    (ne_of_mem_of_not_mem hu h.xa).symm (ne_of_mem_of_not_mem hv h.xa).symm
    (ne_of_mem_of_not_mem hw h.xa).symm uv uw vw h.xy
    (h.cross ha hv) (h.cross ha hw) (h.cross hb hw) (h.cross hc hu)
    (h.left _ ha) (h.left _ hb) (h.left _ hc) (h.right _ hu) (h.right _ hv)
    (h.right _ hw) au bu bv cv cw

#print axioms Arms.no_block
#print axioms Arms.path
end Bounds766.EdgeCube
