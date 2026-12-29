import ErdosGraph3.JoinThetaPattern

/-!
# Assembling a copy from anchors, paths and leaves

The internal order is recorded by a single embedding f.
The leaves use a second embedding g with image disjoint
from the first.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y : V} {t k : ℕ}

def anchor (x y : V) : Bool → V
  | false => x
  | true => y

def position (x y : V) (f : Vert t → V) (g : Fin k → V) : Nodes t k → V
  | .inl b => anchor x y b
  | .inr (.inl z) => f z
  | .inr (.inr i) => g i

lemma position_inj (xy : x ≠ y) (f : Vert t ↪ V) (g : Fin k ↪ V)
    (a : ∀ z, f z ≠ x ∧ f z ≠ y) (b : ∀ i, g i ≠ x ∧ g i ≠ y)
    (d : ∀ i z, g i ≠ f z) :
    Function.Injective (position x y f g) := by
  rintro ((_ | _) | z | i) ((_ | _) | w | j) <;>
    simp [position,anchor] <;> grind

def Routes (G : SimpleGraph V) (f : Vert t → V) :=
  ∀ i, G.Adj (f (.inl false)) (f (.inr (i,false))) ∧
    G.Adj (f (.inr (i,false))) (f (.inr (i,true))) ∧
    G.Adj (f (.inr (i,true))) (f (.inl true))

lemma routes_of_theta {f : Vert t → V} (h : theta t ≤ G.comap f) : Routes G f := by
  rw [theta,fromEdgeSet_le] at h
  have w (p : Fin 3 × Fin t) : tag p ∈ (G.comap f).edgeSet :=
    h ⟨⟨p,rfl⟩,fun d => Set.disjoint_left.mp tag_simple ⟨p,rfl⟩ d⟩
  intro i
  exact ⟨w (0,i),w (1,i),w (2,i)⟩

theorem build_cone (xy : G.Adj x y) (f : Vert t ↪ V) (g : Fin k ↪ V)
    (a : ∀ z, f z ≠ x ∧ f z ≠ y) (b : ∀ i, g i ≠ x ∧ g i ≠ y)
    (d : ∀ i z, g i ≠ f z) (r : Routes G f)
    (l : ∀ i, G.Adj (f (.inl false)) (g i))
    (c : ∀ z, G.Adj (anchor x y (shade (k := k) (.inl z))) (f z))
    (m : ∀ i, G.Adj y (g i)) : cone t k ⊑ G := by
  refine isContained_iff_exists_le_comap.mpr ⟨⟨_,position_inj xy.ne f g a b d⟩,?_⟩
  rw [cone,fromEdgeSet_le]
  rintro _ ⟨⟨(_ | (z | i) | j | ⟨p,u⟩),rfl⟩,_⟩
  · exact xy
  · exact c z
  · exact m i
  · exact l j
  fin_cases p
  · exact (r u).1
  · exact (r u).2.1
  exact (r u).2.2

#print axioms position_inj
#print axioms routes_of_theta
#print axioms build_cone
end Bounds766.Join
