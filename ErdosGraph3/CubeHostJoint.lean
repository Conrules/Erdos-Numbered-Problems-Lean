import ErdosGraph3.CubeHostPair
import ErdosGraph3.CubeHostBudget

/-!
# A double loss at two contributing endpoints

Both weak endpoints touch heavy blocks. If neither gets
a witness from the other, those heavy blocks provide
distinct outside witnesses. At most five edges are then
possible between the two triples.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

lemma Weak.first (w : Weak G f i) : #(part f i) = 3 :=
  w.1.choose_spec.2.1

lemma Weak.extend (w : Weak G f i) (t : j ∉ witnesses G f i) :
    ∃ v, outside G f i j v := by
  obtain ⟨k,h⟩ := w.1
  obtain ⟨a,_,b,hb,m⟩ := focus h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨u,hu,_,_,bu,_⟩ := triple h.2.2.1 hb
  have q (x : V) (hx : x ∈ part f i) : G.Adj u x := Adj.symm <| by
    by_contra e
    exact bu (m _ hx _ hu e).2.symm
  exact ⟨u,(fun e => t (mem_witnesses.mpr ⟨u,e,q⟩)),q⟩

lemma Weak.avoid (w : Weak G f i) (t : j ∉ witnesses G f i) (v : V) :
    ∃ u, outside G f i j u ∧ v ≠ u := by
  by_contra h
  have s : Single G f i j := by
    have a (x : V) (hx : outside G f i j x) : v = x :=
      of_not_not fun p => h ⟨x,hx,p⟩
    exact fun _ _ ax ay => (a _ ax).symm.trans (a _ ay)
  obtain ⟨k,r⟩ := w.1
  have e := r.unique s
  subst k
  have z := no_witness r.2.1 t
  rw [r.2.2.1] at z
  have u := r.2.2.2
  omega

lemma both (no : ¬Q3 ⊑ G) (ij : i ≠ j) (a : Weak G f i) (b : Weak G f j)
    (t : j ∉ witnesses G f i) (u : i ∉ witnesses G f j) :
    block G f i j ≤ 5 := by
  obtain ⟨x,p⟩ := b.extend u
  obtain ⟨y,q,e⟩ := a.avoid t x
  by_contra! z
  exact no (paired_six ij a.first b.first t u z p q e)

#print axioms Weak.extend
#print axioms Weak.avoid
#print axioms both
end Bounds576.Host
