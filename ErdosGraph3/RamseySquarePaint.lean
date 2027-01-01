import ErdosGraph3.RamseySquareMono

/-!
# Projecting a homogeneous set to either input colouring

A pure edge uses the colouring of the second coordinates.
A transversal uses the colouring of the first coordinates.
For later variants the remaining mixed rule is a parameter.
-/

noncomputable section
namespace Bounds562.Step.Square
open Finset Bounds86
open scoped Classical

variable {V I : Type} {f : V → I} {S T U : Finset V} {D : Finset I}
  {k m n r d e l s : ℕ} {i j : I}

variable {c : Finset V → Bool} {b : Bool}

variable {J : Type} {A : Finset I → Bool} {B : Finset J → Bool}
  {X : Finset (I × J)} {C : Finset (I × J) → Bool}

def paint (r : ℕ) (A : Finset I → Bool) (B : Finset J → Bool)
    (C : Finset (I × J) → Bool) (X : Finset (I × J)) :=
  if #(X.image Prod.fst) = r then A (X.image Prod.fst) else
    if #(X.image Prod.fst) ≤ 1 then B (X.image Prod.snd) else C X

lemma outer (h : MonoOn r (paint r A B C) X b) :
    MonoOn r A (X.image Prod.fst) b := by
  intro D l a
  obtain ⟨U,j,e,k⟩ := representatives l
  simpa only [paint,e,a,if_true] using h _ j (k.trans a)

def slots (X : Finset (I × J)) (i : I) :=
  (fiber Prod.fst X i).image Prod.snd

lemma count (X : Finset (I × J)) (i : I) :
    #(slots X i) = #(fiber Prod.fst X i) := by
  apply card_image_of_injOn
  intro a l b m g
  exact Prod.ext ((mem_filter.mp l).2.trans (mem_filter.mp m).2.symm) g

lemma inner (h : MonoOn r (paint r A B C) X b) (a : 2 ≤ r) (i : I) :
    MonoOn r B (slots X i) b := by
  intro D l q
  obtain ⟨U,x,y,z⟩ := representatives l
  have p : #(U.image Prod.fst) ≤ 1 := by
    apply card_le_one.mpr
    intro b h c g
    obtain ⟨u,j,rfl⟩ := mem_image.mp h
    obtain ⟨v,k,rfl⟩ := mem_image.mp g
    exact (mem_filter.mp (x j)).2.trans (mem_filter.mp (x k)).2.symm
  have w := h U (x.trans (sub _ _ _)) (z.trans q)
  rwa [paint,if_neg (show #(U.image Prod.fst) ≠ r by omega),if_pos p,y] at w

lemma limits (a : Avoid A r k b) (u : Avoid B r k b)
    (p : 2 ≤ r) (h : MonoOn r (paint r A B C) X b) :
    #(X.image Prod.fst) < k ∧ ∀ i, #(fiber Prod.fst X i) < k := by
  refine ⟨lt_of_not_ge (fun t => a.up t _ rfl (outer h)),fun i => ?_⟩
  rw [←count]
  exact lt_of_not_ge fun t => u.up t _ rfl (inner h p i)

#print axioms outer
#print axioms inner
#print axioms limits
end Bounds562.Step.Square
