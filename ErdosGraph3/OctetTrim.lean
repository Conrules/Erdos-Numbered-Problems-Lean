import ErdosGraph3.OctetEscape
import ErdosGraph3.OctetFrame

/-!
# Discarding columns with ties or cut violations

Eight rows have colour counts at most d. After deleting all the
bad columns we need more than 63d/8 columns left. This suffices
for every symbol to occur in over one ninth of each remaining row.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

def pairs : Finset (I × I) := {p | p.1 < p.2}

theorem pair_count : #pairs = 28 := by decide +kernel

theorem in_pairs {i j : I} : (i,j) ∈ pairs ↔ i < j := by simp [pairs]

def cutsOf (u : I × I → ℕ) (i j : I) :=
  if i < j then u (i,j) else u (j,i)

theorem cuts_sym (u : I × I → ℕ) (i j : I) : cutsOf u i j = cutsOf u j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [cutsOf,h,h.not_gt]
  · rfl
  simp [cutsOf,h,h.not_gt]

variable {V : Type*} {X : I → V → I} {U Y : Finset V} {d : ℕ}

theorem dense_cell {i : I} (h : cap (X i) U d) (hs : Y ⊆ U) (hd : 63*d < 8*#Y) (t : I) :
    Fintype.card Y < 9*#{z : Y | X i z = t} := by
  have hu : cap (fun z : Y => X i z) univ d := by
    intro a
    refine le_trans ?_ (h a)
    apply card_le_card_of_injOn (fun z : Y => z.val)
    · intro z hz
      exact mem_filter.mpr ⟨hs z.property,(mem_filter.mp hz).2⟩
    exact Subtype.val_injective.injOn
  have h₁ := hu.upper ({t}ᶜ : Finset I)
  rw [card_compl,card_singleton,Fintype.card_fin] at h₁
  have he : #(sectionOf (fun z : Y => X i z) univ {t}ᶜ) +
      #{z : Y | X i z = t} = #Y := by
    unfold sectionOf
    simp only [mem_compl,mem_singleton]
    rw [add_comm,card_filter_add_card_filter_not,card_univ,Fintype.card_coe]
  rw [Fintype.card_coe]
  omega

def removed (X : I → V → I) (U : Finset V) (u : I × I → ℕ) :=
  pairs.biUnion fun p => defects (X p.1) (X p.2) U (u p)

theorem trimmed_frame (ha : ∀ i, cap (X i) U d) {u : I × I → ℕ}
    (hc : ∀ p ∈ pairs, u p ∈ cuts) (hd : 63*d < 8*#(U \ removed X U u)) :
    Nonempty (Frame ↥(U \ removed X U u)) := by
  let Y := U \ removed X U u
  have low (i j : I) (lt : i < j) (z : Y) :
      X i z ≠ X j z ∧ side (cutsOf u i j) (X i z) = side (cutsOf u i j) (X j z) := by
    have hz := mem_sdiff.mp z.property
    have bad : z.val ∉ defects (X i) (X j) U (u (i,j)) :=
      fun he => hz.2 (mem_biUnion.mpr ⟨(i,j),in_pairs.mpr lt,he⟩)
    simp only [defects,mem_filter,hz.1,true_and,not_or,not_not] at bad
    rw [cutsOf,if_pos lt]
    exact bad
  refine ⟨⟨fun i z => X i z,cutsOf u,cuts_sym u,?_,?_,?_,?_⟩⟩
  · intro i j hn
    rcases lt_or_gt_of_ne hn with lt|gt
    · rw [cutsOf,if_pos lt]; exact hc _ (in_pairs.mpr lt)
    rw [cutsOf,if_neg gt.not_gt]; exact hc _ (in_pairs.mpr gt)
  · intro i j hn z
    rcases lt_or_gt_of_ne hn with lt|gt
    · exact (low i j lt z).1
    exact (low j i gt z).1.symm
  · intro i j hn z
    rcases lt_or_gt_of_ne hn with lt|gt
    · exact (low i j lt z).2
    rw [cuts_sym]
    exact (low j i gt z).2.symm
  intro i a
  exact dense_cell (X := X) (i := i) (ha i) sdiff_subset hd a

#print axioms dense_cell
#print axioms trimmed_frame
end Bounds811.Octet
