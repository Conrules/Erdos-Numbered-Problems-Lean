import ErdosGraph3.OctetQuad

/-!
# Renaming a four-row pattern

We allow an arbitrary permutation of the eight colours and an
arbitrary reordering of the four distinguished rows. A pattern
obtained this way must still occur in some frame of the same size.
-/

namespace Bounds811.Octet
open Finset

abbrev J := Fin 4

def Quad.edge (q : Quad) : J → J → ℕ :=
  ![![0,q.a,q.b,q.d], ![q.a,0,q.c,q.e],
    ![q.b,q.c,0,q.f], ![q.d,q.e,q.f,0]]

def Quad.reorder (q : Quad) (f : J → J) : Quad :=
  ⟨q.edge (f 0) (f 1),q.edge (f 0) (f 2),q.edge (f 1) (f 2),
    q.edge (f 0) (f 3),q.edge (f 1) (f 3),q.edge (f 2) (f 3)⟩

def Occurs (V : Type*) [Fintype V] (q : Quad) :=
  ∃ (F : Frame V) (i j k l : I), distinct i j k l ∧ F.face i j k l = q

variable {V : Type*} [Fintype V] {q : Quad}

theorem Occurs.relabel (h : Occurs V q) (p : Perm) : Occurs V (q.map p) := by
  obtain ⟨F,i,j,k,l,hd,rfl⟩ := h
  exact ⟨F.relabel p,i,j,k,l,hd,rfl⟩

theorem Occurs.reorder (h : Occurs V q) {f : J → J} (hf : Function.Injective f) :
    Occurs V (q.reorder f) := by
  obtain ⟨F,i,j,k,l,hd,rfl⟩ := h
  let r : J → I := ![i,j,k,l]
  have hr : Function.Injective r := by
    intro a b he
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hd
    fin_cases a <;> fin_cases b <;> simp [r] at he ⊢ <;> grind
  have hh (a b : J) (ne : a ≠ b) :
      F.wall (r (f a)) (r (f b)) = (F.face i j k l).edge (f a) (f b) := by
    have hn := hf.ne ne
    generalize f a = x at *
    generalize f b = y at *
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact (hn rfl).elim | exact F.sym _ _
  have h₁ := hr.comp hf
  refine ⟨F,r (f 0),r (f 1),r (f 2),r (f 3),?_,?_⟩
  · exact ⟨h₁.ne (by decide : (0:J) ≠ 1),h₁.ne (by decide : (0:J) ≠ 2),
      h₁.ne (by decide : (1:J) ≠ 2),h₁.ne (by decide : (0:J) ≠ 3),
      h₁.ne (by decide : (1:J) ≠ 3),h₁.ne (by decide : (2:J) ≠ 3)⟩
  change Quad.mk _ _ _ _ _ _ = _
  rw [hh 0 1 (by decide),hh 0 2 (by decide),hh 1 2 (by decide),
    hh 0 3 (by decide),hh 1 3 (by decide),hh 2 3 (by decide)]
  rfl

def rowMap (x : ℕ) (i : J) := Fin.ofNat 4 (x >>> (3*i.val))
def colourMap (x : ℕ) (i : I) := Fin.ofNat 8 (x >>> (3*i.val))

def carries (q target : Quad) (x y : ℕ) :=
  decide (∀ i j, rowMap x i = rowMap x j → i = j) &&
  decide (∀ i j, colourMap y i = colourMap y j → i = j) &&
  (decide (((q.reorder (rowMap x)).map (colourMap y)) = target))

theorem Occurs.carry (h : Occurs V q) {target : Quad} {x y : ℕ}
    (hc : carries q target x y) : Occurs V target := by
  simp only [carries,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hr,hp⟩,rfl⟩ := hc
  let p : Perm := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    (show Function.Injective (colourMap y) from fun i j => hp i j))
  exact (h.reorder (show Function.Injective (rowMap x) from fun i j => hr i j)).relabel p

#print axioms Occurs.reorder
#print axioms Occurs.carry
end Bounds811.Octet
