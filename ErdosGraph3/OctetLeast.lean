import ErdosGraph3.OctetGuard

/-!
# A starting pattern of minimum priority

Select a four-row configuration of minimum priority among all
frames on the same column set. Its representative still occurs.
Every four rows of that frame inherit the same lower bound on
priority and therefore also on the two shorter tests.
-/

namespace Bounds811.Octet
open Finset
open scoped Classical

structure Base (V : Type*) [Fintype V] where
  F : Frame V
  i : I
  j : I
  k : I
  l : I
  ok : distinct i j k l

variable {V : Type*} [Fintype V]

def Base.first (b : Base V) := b.F.face b.i b.j b.k b.l

def Base.Other (b : Base V) (x : I) :=
  b.i ≠ x ∧ b.j ≠ x ∧ b.k ≠ x ∧ b.l ≠ x

def Base.remaining (b : Base V) := ({b.i,b.j,b.k,b.l} : Finset I)ᶜ

theorem Base.rem (b : Base V) : 4 ≤ #b.remaining := by
  have h : #({b.i,b.j,b.k,b.l} : Finset I) ≤ 4 := by
    have h₁ := card_insert_le b.i {b.j,b.k,b.l}
    have h₂ := card_insert_le b.j {b.k,b.l}
    have h₃ := card_insert_le b.k {b.l}
    rw [card_singleton] at h₃
    omega
  rw [remaining,card_compl,Fintype.card_fin]
  omega

theorem Base.is_other (b : Base V) {x : I} (hx : x ∈ b.remaining) : b.Other x := by
  simp only [remaining,mem_compl,mem_insert,mem_singleton,not_or] at hx
  exact ⟨Ne.symm hx.1,Ne.symm hx.2.1,Ne.symm hx.2.2.1,Ne.symm hx.2.2.2⟩

def Limit (r : ℕ) (q : Quad) :=
  r ≤ rank q ∧ r ≤ cap4 q.a q.b q.c q.d ∧ r ≤ cap5 q.a q.b q.c q.d q.e

def Floor (F : Frame V) (r : ℕ) :=
  ∀ i j k l, distinct i j k l → Limit r (F.face i j k l)

theorem least (check : ∀ q, Occurs V q → Certified V q) (F : Frame V) :
    ∃ (r : ℕ) (b : Base V), (1 ≤ r ∧ r ≤ 69) ∧ b.first = seed r ∧ Floor b.F r := by
  let P (r : ℕ) := ∃ q, Occurs V q ∧ rank q = r
  have init : ∃ r, P r :=
    ⟨_,_,⟨F,0,1,2,3,by decide,rfl⟩,rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec init
  obtain ⟨⟨hr,G,i,j,k,l,hd,hb⟩,_⟩ := check q hq
  refine ⟨rank q,⟨G,i,j,k,l,hd⟩,hr,hb,?_⟩
  intro x y z w h
  have h₁ : Occurs V (G.face x y z w) := ⟨G,x,y,z,w,h,rfl⟩
  have h₂ : rank q ≤ rank (G.face x y z w) := by
    rw [eq]
    exact Nat.find_min' init ⟨_,h₁,rfl⟩
  obtain ⟨_,u,v⟩ := check _ h₁
  exact ⟨h₂,h₂.trans u,h₂.trans v⟩

#print axioms Base.rem
#print axioms least
end Bounds811.Octet
