import ErdosGraph3.OctetGreedy
import ErdosGraph3.OctetTrim

/-!
# Colour pairs and copies in two rows

Each column is labelled by an unordered colour pair, written
in increasing order. A rainbow rectangle uses four different
labels. Replacing any column with the same label preserves the
rainbow property, even if the two entries are interchanged.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

abbrev Label := I × I

def keyOf (x y : I) : Label := (min x y, max x y)

theorem ordered (x y : I) : keyOf x y = (x,y) ∨ keyOf x y = (y,x) := by
  rcases le_total x y with h|h
  · exact Or.inl (by simp [keyOf,min_eq_left h,max_eq_right h])
  exact Or.inr (by simp [keyOf,min_eq_right h,max_eq_left h])

theorem key_or {x y i j : I} (h : keyOf x y = keyOf i j) :
    x = i ∧ y = j ∨ x = j ∧ y = i := by
  rcases ordered x y with e|e <;> rcases ordered i j with f|f <;>
    rw [e,f,Prod.mk.injEq] at h <;> grind

variable {V : Type*} {a b : V → I} {U Z Y : Finset V}

def label (a b : V → I) (z : V) := keyOf (a z) (b z)

def pattern (a b : V → I) (Z : Finset V) : Finset Label := Z.image (label a b)

def copies (a b : V → I) (U : Finset V) :=
  U.powerset.filter fun Z => #Z = 4 ∧ UsesAll a b Z

theorem mem_copies : Z ∈ copies a b U ↔ Z ⊆ U ∧ #Z = 4 ∧ UsesAll a b Z := by
  simp [copies]

theorem UsesAll.distinct (h : UsesAll a b Z) {z : V} (hz : z ∈ Z) : a z ≠ b z := by
  intro e
  have eq : (⟨z,hz⟩,true) = ((⟨z,hz⟩,false) : Z × Bool) := h.1 e
  simp at eq

theorem UsesAll.labels (h : UsesAll a b Z) : Set.InjOn (label a b) (↑Z) := by
  intro x hx y hy he
  rcases key_or he with eq|eq
  · have e : (⟨x,hx⟩,true) = ((⟨y,hy⟩,true) : Z × Bool) := h.1 eq.1
    exact congrArg (fun p => p.1.val) e
  have e : (⟨x,hx⟩,true) = ((⟨y,hy⟩,false) : Z × Bool) := h.1 eq.1
  exact congrArg (fun p => p.1.val) e

theorem UsesAll.transfer (h : UsesAll a b Z) (hc : #Y = 4)
    (hs : pattern a b Z ⊆ pattern a b Y) : UsesAll a b Y := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro i
    obtain ⟨⟨⟨z,hz⟩,f⟩,he⟩ := h.2 i
    obtain ⟨y,hy,eq⟩ := mem_image.mp (hs (mem_image_of_mem (label a b) hz))
    change entry a b z f = i at he
    rcases key_or eq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · refine ⟨(⟨y,hy⟩,f),?_⟩
      change entry a b y f = i
      simpa only [entry,h₁,h₂] using he
    refine ⟨(⟨y,hy⟩,!f),?_⟩
    change entry a b y (!f) = i
    cases f <;> simp [entry,h₁,h₂] at * <;> assumption
  simp [hc,I]

def bad (a b : V → I) (U : Finset V) (E : Finset Label) :=
  ∃ Z ∈ copies a b U, pattern a b Z = E

def inside (a b : V → I) (U : Finset V) (A : Finset Label) :=
  U.filter fun z => label a b z ∈ A

theorem free_inside {A : Finset Label} (h : Free (bad a b U) A) :
    ¬ Rainbow a b (inside a b U A) := by
  rintro ⟨Z,hZ,sz,bij⟩
  have hs : pattern a b Z ⊆ A := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp (hZ hz)).2
  exact h _ hs ⟨Z,mem_copies.mpr ⟨hZ.trans (filter_subset _ _),sz,bij⟩,rfl⟩

#print axioms UsesAll.labels
#print axioms UsesAll.transfer
#print axioms free_inside
end Bounds811.Octet
