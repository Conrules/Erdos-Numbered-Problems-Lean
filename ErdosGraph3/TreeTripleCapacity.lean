import ErdosGraph3.TreeTripleGlue
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Monochromatic capacities

The capacity of a leaf set for one colour is the largest size
of a subset on which every triple has that colour.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

def family (c : Finset V → Bool) (z : Bool) (S : Finset V) :=
  S.powerset.filter (fun X => MonoOn 3 c X z)

def cap (c : Finset V → Bool) (z : Bool) (S : Finset V) : ℕ :=
  (family c z S).sup card

lemma cap_le (c : Finset V → Bool) (z : Bool) (S : Finset V) :
    cap c z S ≤ #S := by
  exact Finset.sup_le fun _ j => card_le_card (mem_powerset.mp (mem_filter.mp j).1)

lemma le_cap (g : X ⊆ S) (h : MonoOn 3 c X z) : #X ≤ cap c z S :=
  Finset.le_sup (f := card) (s := family c z S) (mem_filter.mpr ⟨mem_powerset.mpr g,h⟩)

lemma attained (c : Finset V → Bool) (z : Bool) (S : Finset V) :
    ∃ X ⊆ S, #X = cap c z S ∧ MonoOn 3 c X z := by
  have w : ∅ ∈ family c z S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
    intro E g e
    simp [subset_empty.mp g] at e
  obtain ⟨X,i,q⟩ := exists_mem_eq_sup _ ⟨_,w⟩ card
  obtain ⟨u,p⟩ := mem_filter.mp i
  exact ⟨X,mem_powerset.mp u,q.symm,p⟩

lemma cap_mono (c : Finset V → Bool) (z : Bool) (i : X ⊆ S) :
    cap c z X ≤ cap c z S := by
  obtain ⟨Y,u,w,t⟩ := attained c z X
  rw [←w]
  exact le_cap (u.trans i) t

lemma cap_pos (c : Finset V → Bool) (z : Bool) (i : S.Nonempty) : 0 < cap c z S := by
  obtain ⟨x,h⟩ := i
  have g : MonoOn 3 c {x} z := by
    intro E q t
    have a := card_le_card q
    rw [card_singleton,t] at a
    omega
  exact (card_pos.mpr (singleton_nonempty x)).trans_le (le_cap (singleton_subset_iff.mpr h) g)

variable [DecidableEq V]

theorem cap_sum {g : I → Bool} (d : Disjoint L R)
    (l : Cross e c f L R) (r : Cross e c g R L)
    (u : X ⊆ L) (v : Y ⊆ R) (p : Pairs e f z X) (q : Pairs e g z Y) :
    cap c z X + cap c z Y ≤ cap c z (L ∪ R) := by
  obtain ⟨A,i,w,s⟩ := attained c z X
  obtain ⟨B,j,h,t⟩ := attained c z Y
  have a := i.trans u
  have b := j.trans v
  rw [←w,←h,←card_union_of_disjoint (d.mono a b)]
  apply le_cap (union_subset_union a b)
  exact glue s t (l.mixed (fun _ x _ y => p _ (i x) _ (i y)) a b)
    (r.mixed (fun _ x _ y => q _ (j x) _ (j y)) b a)

#print axioms attained
#print axioms cap_mono
#print axioms cap_sum
end Bounds564
