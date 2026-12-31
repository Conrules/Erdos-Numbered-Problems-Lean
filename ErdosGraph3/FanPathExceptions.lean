import ErdosGraph3.FanPathFresh

/-!
# A small exceptional set for each directed incidence

Reserve short rows at levels two through four. When
there is a high-codegree neighbour v of y at the centre x,
also reserve v, its neighbours in the row, and all its
level-t partners. The last two sets have size at most t
each by trimming.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

def shortRow (G : SimpleGraph V) (t q : ℕ) (x y : V) : Finset V :=
  if #(row G q x y) ≤ 10*t then row G q x y else ∅

def near (G : SimpleGraph V) (t : ℕ) (x y : V) : Finset V :=
  if h : (row G t x y).Nonempty then
    let v := Classical.choose h
    insert v (joint G x v ∪ row G t x v)
  else ∅

def exceptions (G : SimpleGraph V) (t : ℕ) (x y : V) : Finset V :=
  insert y (shortRow G t 2 x y ∪ shortRow G t 3 x y ∪ shortRow G t 4 x y ∪ near G t x y)

lemma short_bound (G : SimpleGraph V) (t q : ℕ) (x y : V) :
    #(shortRow G t q x y) ≤ 10*t := by
  unfold shortRow
  split
  · assumption
  simp

lemma near_bound (tid : Tidy G t) (x y : V) :
    #(near G t x y) ≤ 2*t := by
  unfold near
  split
  next h =>
    let v := Classical.choose h
    have a : G.Adj x v := (mem_row.mp (Classical.choose_spec h)).1
    have b := tid.low a
    have c := tid.short a
    apply (card_insert_le _ _).trans
    have d := card_union_le (joint G x v) (row G t x v)
    change #(joint G x v ∪ row G t x v) + 1 ≤ 2*t
    omega
  simp

lemma exception_bound (tid : Tidy G t) (x y : V) :
    #(exceptions G t x y) ≤ 33*t := by
  have h := card_union_le (shortRow G t 2 x y) (shortRow G t 3 x y)
  have i := card_union_le (shortRow G t 2 x y ∪ shortRow G t 3 x y) (shortRow G t 4 x y)
  have j := card_union_le
    (shortRow G t 2 x y ∪ shortRow G t 3 x y ∪ shortRow G t 4 x y) (near G t x y)
  have u := short_bound G t 2 x y
  have v := short_bound G t 3 x y
  have w := short_bound G t 4 x y
  have z := near_bound tid x y
  have := tid.large
  unfold exceptions
  apply (card_insert_le _ _).trans
  omega

lemma clean (h : z ∉ exceptions G t x y) :
    y ≠ z ∧ z ∉ shortRow G t 2 x y ∧ z ∉ shortRow G t 3 x y ∧
      z ∉ shortRow G t 4 x y ∧ z ∉ near G t x y := by
  simp only [exceptions,mem_insert,mem_union,not_or] at h
  exact ⟨Ne.symm h.1,h.2.1.1.1,h.2.1.1.2,h.2.1.2,h.2.2⟩

lemma many_of_clean (p : Bar G x y z u) (b : q ≤ #(joint G y z))
    (h : z ∉ shortRow G t q x y) : 10*t < #(row G q x y) := by
  by_contra! r
  rw [shortRow,if_pos r] at h
  exact h (mem_row.mpr ⟨p.xz,p.yz,b⟩)

lemma pick (p : Bar G x y z u) (h : z ∉ near G t x y) (s : (row G t x y).Nonempty) :
    ∃ v ∈ row G t x y, v ∉ ({x,y,z,u} : Finset V) ∧ v ∉ row G t x z := by
  let v := Classical.choose s
  have a : v ∈ row G t x y := Classical.choose_spec s
  have b := mem_row.mp a
  rw [near,dif_pos s] at h
  change z ∉ insert v (joint G x v ∪ row G t x v) at h
  simp only [mem_insert,mem_union,not_or] at h
  have e : v ≠ u := by
    intro eq
    exact h.2.1 (mem_joint.mpr ⟨p.xz,by rw [eq]; exact p.zu.symm⟩)
  refine ⟨v,a,?_,fun r => h.2.2 (swap p.xz r)⟩
  simp only [mem_insert,mem_singleton,not_or]
  exact ⟨b.1.ne.symm,b.2.1.symm,Ne.symm h.1,e⟩

#print axioms exception_bound
#print axioms many_of_clean
#print axioms pick
end Bounds766.Fan
