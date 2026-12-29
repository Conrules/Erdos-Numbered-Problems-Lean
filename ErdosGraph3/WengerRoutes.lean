import ErdosGraph3.ThetaPathLeaves

/-!
# Unique non-returning walks of length three

A bipartite graph without four- or six-cycles has at most one
path of length three between a pair of vertices, and no such
path between adjacent vertices. We use those two properties
directly to simplify the transfer to smaller patterns.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {x y a b u v : V} {p q : V × V} {k n m t l : ℕ}

structure Clear (G : SimpleGraph V) : Prop where
  apart : ∀ ⦃x y a b⦄, Route G x y (a,b) → ¬ G.Adj x y
  unique : ∀ ⦃x y a b u v⦄, Route G x y (a,b) → Route G x y (u,v) → a = u ∧ b = v

lemma rev (r : Route G x y (a,b)) : Route G y x (b,a) :=
  ⟨r.2.2.1,r.2.1.symm,r.1,r.2.2.2.2,r.2.2.2.1⟩

lemma take_path (f : G.Copy H) (r : Route G x y (a,b)) :
    Route H (f x) (f y) (f a,f b) :=
  ⟨f.toHom.map_rel' r.1,f.toHom.map_rel' r.2.1,f.toHom.map_rel' r.2.2.1,
    f.injective.ne r.2.2.2.1,f.injective.ne r.2.2.2.2⟩

theorem Clear.of_copy (h : Clear H) (m : G ⊑ H) : Clear G := by
  obtain ⟨f⟩ := m
  constructor
  · exact fun _ _ _ _ p e => h.apart (take_path f p) (f.toHom.map_rel' e)
  intro x y a b u v r s
  have t := h.unique (take_path f r) (take_path f s)
  exact ⟨f.injective t.1,f.injective t.2⟩

lemma preimage (f : V ↪ W) {x y a b : W} (h : Route (G.map f) x y (a,b)) :
    ∃ X Y A B, f X = x ∧ f Y = y ∧ f A = a ∧ f B = b ∧ Route G X Y (A,B) := by
  obtain ⟨xa,ab,yb,ne,nd⟩ := h
  change (G.map f).Adj x a at xa
  change (G.map f).Adj y b at yb
  obtain ⟨X,A,e,rfl,rfl⟩ := (map_adj f G _ _).mp xa
  obtain ⟨Y,B,d,rfl,rfl⟩ := (map_adj f G _ _).mp yb
  exact ⟨X,Y,A,B,rfl,rfl,rfl,rfl,e,map_adj_apply.mp ab,d,
    fun u => ne (congrArg f u),fun u => nd (congrArg f u)⟩

theorem Clear.push (h : Clear G) (f : V ↪ W) : Clear (G.map f) := by
  constructor
  · intro x y a b r e
    obtain ⟨X,Y,A,B,rfl,rfl,_,_,p⟩ := preimage f r
    exact h.apart p (map_adj_apply.mp e)
  intro x y a b u v r s
  obtain ⟨X,Y,A,B,rfl,rfl,rfl,rfl,p⟩ := preimage f r
  obtain ⟨X',Y',U,V',i,j,rfl,rfl,q⟩ := preimage f s
  obtain rfl := f.injective i
  obtain rfl := f.injective j
  have t := h.unique p q
  exact ⟨congrArg f t.1,congrArg f t.2⟩

#print axioms Clear.of_copy
#print axioms Clear.push
end Bounds766.Wenger
