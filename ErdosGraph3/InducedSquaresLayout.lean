import ErdosGraph3.InducedSquaresLists

/-!
# Cubic graphs as a matched pair of squares

The Boolean parameter records whether the two pairs of opposite
vertices agree across the matching.
-/

noncomputable section
namespace Bounds614.Squares
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

def slot (c : Bool) (i : Fin 4) : Bool := decide (i = 0 ∨ i = special c)

def joined (cube : Bool) (u v : Bool × Fin 4) : Prop :=
  if u.1 = v.1 then slot (!u.1 || cube) u.2 ≠ slot (!u.1 || cube) v.2 else u.2 = v.2

instance (c : Bool) (u v : Bool × Fin 4) : Decidable (joined c u v) := by
  unfold joined
  infer_instance

lemma in_face {p : Fin 4 → V} {c : Bool} (a : Face G A) (t : List4 A p)
    (v : ¬G.Adj (p 0) (p (special c))) {i j : Fin 4}
    (w : slot c i ≠ slot c j) : G.Adj (p i) (p j) := by
  have r : special c ≠ 0 := by cases c <;> decide
  have e := t.inj.ne r
  have m (l n : Fin 4) (u : l = 0 ∨ l = special c)
      (b : ¬(n = 0 ∨ n = special c)) : G.Adj (p l) (p n) := by
    push Not at b
    rcases u with rfl | rfl
    · exact cross_face a (t.inside _) (t.inside _) e v (t.inside _) (t.inj.ne b.1) (t.inj.ne b.2)
    · exact cross_face a (t.inside _) (t.inside _) e.symm (fun k => v k.symm)
        (t.inside _) (t.inj.ne b.2) (t.inj.ne b.1)
  by_cases s : i = 0 ∨ i = special c
  · refine m i j s fun o => w ?_
    simp [slot,s,o]
  refine (m j i (by
    by_contra o
    exact w (by simp [slot,s,o])) s).symm

theorem layout (h : Cubic G S) :
    ∃ (c : Bool) (g : Bool × Fin 4 → V), Function.Injective g ∧
      (∀ i, g i ∈ S) ∧ ∀ i j, joined c i j → G.Adj (g i) (g j) := by
  obtain ⟨A,B,rfl,d,a,b⟩ := pair_faces h
  obtain ⟨f,l⟩ := matching h d a b
  obtain ⟨p,c,t,o,r⟩ := lists l a b
  have u : List4 B (f ∘ p) := ⟨fun i j w => t.inj
    (l.inj (t.inside i) (t.inside j) w),fun i => l.target _ (t.inside i)⟩
  let g : Bool × Fin 4 → V := fun i => if i.1 then f (p i.2) else p i.2
  have e (i j : Fin 4) : p i ≠ f (p j) :=
    fun z => Finset.disjoint_left.mp d (t.inside i) (z.symm ▸ l.target _ (t.inside j))
  refine ⟨c,g,?_,?_,?_⟩
  · rintro ⟨_|_,i⟩ ⟨_|_,j⟩ w
    · exact congrArg (Prod.mk false) (t.inj w)
    · exact (e i j w).elim
    · exact (e j i w.symm).elim
    · exact congrArg (Prod.mk true) (u.inj w)
  · rintro ⟨_|_,i⟩
    · exact mem_union_left _ (t.inside i)
    · exact mem_union_right _ (u.inside i)
  rintro ⟨_|_,i⟩ ⟨_|_,j⟩ w
  · exact in_face (c:=true) a t o (i:=i) (j:=j) w
  · have v : i = j := w
    subst j
    exact l.join _ (t.inside i)
  · have v : i = j := w
    subst j
    exact (l.join _ (t.inside i)).symm
  · exact in_face (c:=c) b u r (i:=i) (j:=j) w

#print axioms in_face
#print axioms layout
end Bounds614.Squares
