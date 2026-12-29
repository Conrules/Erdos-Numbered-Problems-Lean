import ErdosGraph3.SevenBrownSphere

/-!
# A finite K₃,₃-free graph

A version of Brown's quadratic construction. See W. G. Brown,
On graphs that do not contain a Thomsen graph (1966),
https://doi.org/10.4153/CMB-1966-036-2 . Each part of a putative
copy determines a plane of differences, and the two planes
would be orthogonal for the nondegenerate polar form.
-/

noncomputable section
namespace Bounds766.Brown
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W} {n k m l : ℕ}

def No33 (G : SimpleGraph V) := ∀ ⦃a b c⦄, Apart a b c → #(triple G a b c) ≤ 2

lemma No33.of_copy (s : No33 G) (c : H ⊑ G) : No33 H := by
  obtain ⟨f⟩ := c
  intro a b c t
  have u : (triple H a b c).image f ⊆ triple G (f a) (f b) (f c) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨p,q,r⟩ := mem_triple.mp hx
    exact mem_triple.mpr ⟨f.toHom.map_rel' p,f.toHom.map_rel' q,f.toHom.map_rel' r⟩
  have b := (card_le_card u).trans (s
    ⟨f.injective.ne t.1,f.injective.ne t.2.1,f.injective.ne t.2.2⟩)
  rwa [card_image_of_injective _ (show Function.Injective f from f.injective)] at b

variable {F : Type*} [Field F] {d t : F} {a b c x y z u v w : F × F × F}

def graph (d : F) : SimpleGraph (F × F × F) where
  Adj a b := a ≠ b ∧ Q (a-b) = d
  symm := by
    constructor
    intro a b e
    have h : Q (b-a) = Q (a-b) := by simp [Q]; ring
    exact ⟨e.1.symm,h.trans e.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma dual_inj (two : (2:F) ≠ 0) : Function.Injective (dual (F := F)) := by
  intro x y h
  simp only [dual,Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext h.1 (mul_left_cancel₀ two h.2.2))

lemma dual_independent (two : (2:F) ≠ 0) (h : Independent x y) :
    Independent (dual x) (dual y) := by
  refine ⟨?_,?_⟩
  · intro e
    apply h.1
    apply dual_inj two
    rw [e]
    simp [dual,Prod.ext_iff]
  intro t e
  apply h.2 t
  apply dual_inj two
  rw [e]
  simp [dual]
  ring

lemma around (hd : BadSquare d) (p : (graph d).Adj a x)
    (q : (graph d).Adj b x) (r : (graph d).Adj c x) (s : Apart a b c) :
    Independent (b-a) (c-a) := by
  have t : Apart (a-x) (b-x) (c-x) :=
    ⟨fun e => s.1 (sub_left_inj.mp e),fun e => s.2.1 (sub_left_inj.mp e),
      fun e => s.2.2 (sub_left_inj.mp e)⟩
  simpa only [sub_sub_sub_cancel_right] using independent hd p.2 q.2 r.2 t

lemma rect (ax : (graph d).Adj a x) (bx : (graph d).Adj b x)
    (ay : (graph d).Adj a y) (bye : (graph d).Adj b y) :
    inner3 (dual (b-a)) (y-x) = 0 := by
  have p := ax.2
  have q := bx.2
  have r := ay.2
  have s := bye.2
  simp [Q,dual,inner3] at p q r s ⊢
  linear_combination -p + q + r - s

theorem brown_free [Fintype F] (two : (2:F) ≠ 0) (hd : BadSquare d) : No33 (graph d) := by
  intro a b c abc
  by_contra! large
  obtain ⟨x,y,z,hx,hy,hz,t⟩ := two_lt_card_iff.mp large
  obtain ⟨ax,bx,cx⟩ := mem_triple.mp hx
  obtain ⟨ay',by',cy⟩ := mem_triple.mp hy
  obtain ⟨az,bz,cz⟩ := mem_triple.mp hz
  exact not_two_planes (dual_independent two (around hd ax bx cx abc))
    (around hd ax.symm ay'.symm az.symm t)
    (rect ax bx ay' by') (rect ax cx ay' cy)
    (rect ax bx az bz) (rect ax cx az cz)

#print axioms No33.of_copy
#print axioms rect
#print axioms brown_free
end Bounds766.Brown
