import ErdosGraph3.CubeHostOverlay

/-!
# An obstruction using the two remaining vertices

A projected triple needs two neighbours for each of
its vertices in the opposite triple and another neighbour
outside that triple. We can rule out one of these two
conditions separately for each pair of fibres.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} {G : SimpleGraph V} {π : V → U}
  {a b c d x y z w : V} {i j k l : Fin 4}

open Bounds766.Seven

def Obstruction (G : SimpleGraph V) (π : V → U) (s t : U) : Prop :=
  ∃ v, π v = s ∧ ((∀ x y, G.Adj v x → G.Adj v y → π x = t → π y = t → x = y) ∨
    (∀ x, G.Adj v x → π x = t))

lemma fill_three (th : Three π) (u : Triple π a b c) (h : π d = π a) :
    d = a ∨ d = b ∨ d = c := by
  by_contra! e
  exact th ![a,b,c,d] (four_inj u.1 u.2.1 (Ne.symm e.1) u.2.2.1
    (Ne.symm e.2.1) (Ne.symm e.2.2)) ⟨u.2.2.2,h.symm⟩

lemma extendable (th : Three π) (u : Triple π a b c) (v : Triple π x y z)
    (ay : G.Adj a y) (az : G.Adj a z) (bx : G.Adj b x)
    (bz : G.Adj b z) (cx : G.Adj c x) (cy : G.Adj c y)
    (aw : G.Adj a w) (bw : G.Adj b w) (cw : G.Adj c w) (e : π w ≠ π x) :
    ¬Obstruction G π (π a) (π x) := by
  rintro ⟨p,h,q⟩
  have m := fill_three th u h
  obtain ⟨xy,xz,yz,sy,sz⟩ := v
  rcases q with r|r
  · rcases m with rfl|rfl|rfl
    · exact yz (r _ _ ay az sy.symm sz.symm)
    · exact xz (r _ _ bx bz rfl sz.symm)
    exact xy (r _ _ cx cy rfl sy.symm)
  rcases m with rfl|rfl|rfl
  · exact e (r _ aw)
  · exact e (r _ bw)
  exact e (r _ cw)

theorem obstruction_free (t : Three π) (c : Collapses π G)
    (blockers : ∀ s t, s ≠ t → Obstruction G π s t ∨ Obstruction G π t s) :
    ¬ Q3 ⊑ G := by
  rintro ⟨φ⟩
  let r := φ ∘ evenWord
  let s := φ ∘ oddWord
  have a : Function.Injective r := φ.injective.comp even_inj
  have d : Function.Injective s := φ.injective.comp odd_inj
  have e (i j : Fin 4) (h : i ≠ j) : G.Adj (r i) (s j) := φ.toHom.map_rel' (cross h)
  have f (i j k l : Fin 4) (g : i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l) :
      π (r i) = π (r j) ∨ π (s k) = π (s l) :=
    c (e i k g.1) (e j k g.2.1) (e i l g.2.2.1) (e j l g.2.2.2)
  obtain ⟨i,j,k,ij,ik,jk,u,v⟩ := faces (t r a) (t s d)
    (f 0 1 2 3 (by decide)) (f 0 2 1 3 (by decide)) (f 0 3 1 2 (by decide))
    (f 1 2 0 3 (by decide)) (f 1 3 0 2 (by decide)) (f 2 3 0 1 (by decide))
  have diff (m n : Fin 4) : r m ≠ s n := φ.injective.ne (disjoint_words m n)
  have w : π (r i) ≠ π (s i) :=
    fun eq => t ![r i,r j,r k,s i]
      (four_inj (a.ne ij) (a.ne ik) (diff _ _) (a.ne jk) (diff _ _) (diff _ _))
      ⟨⟨u.1,u.2⟩,eq⟩
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j,k} : Finset (Fin 4)) < #univ by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt card_le_three (by decide))
  simp only [mem_insert,mem_singleton,not_or] at hl
  have il := Ne.symm hl.1
  have jl := Ne.symm hl.2.1
  have kl := Ne.symm hl.2.2
  have rr : π (r l) ≠ π (r i) := fun h =>
    t ![r i,r j,r k,r l] (four_inj (a.ne ij) (a.ne ik) (a.ne il) (a.ne jk)
      (a.ne jl) (a.ne kl)) ⟨u,h.symm⟩
  have ss : π (s l) ≠ π (s i) := fun h =>
    t ![s i,s j,s k,s l] (four_inj (d.ne ij) (d.ne ik) (d.ne il) (d.ne jk)
      (d.ne jl) (d.ne kl)) ⟨v,h.symm⟩
  have m := triple_of_same a ij ik jk u
  have n := triple_of_same d ij ik jk v
  rcases blockers _ _ w with b|b
  · exact extendable t m n (e i j ij) (e i k ik) (e j i ij.symm) (e j k jk)
      (e k i ik.symm) (e k j jk.symm) (e i l il) (e j l jl) (e k l kl) ss b
  exact extendable t n m (e j i ij.symm).symm (e k i ik.symm).symm (e i j ij).symm
    (e k j jk.symm).symm (e i k ik).symm (e j k jk).symm (e l i il.symm).symm
    (e l j jl.symm).symm (e l k kl.symm).symm rr b

#print axioms extendable
#print axioms obstruction_free
end Bounds576.Host
