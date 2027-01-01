import ErdosGraph3.RamseyObstructionNecessity

/-!
# One avoiding input with both large monochromatic sets

Take a blue block of k−1 coordinates and k−r further coordinates.
An r-set is blue precisely when contained in the block. Every
k-set contains an edge of each colour. A second block consisting
of the extra coordinates and r−1 blue coordinates witnesses the
other monochromatic set of size k−1.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

variable {D E : Finset (Fin n)} {S T : Finset (Word n)}

def block (D : Finset (Fin n)) (E : Finset (Fin n)) := decide (¬ E ⊆ D)

lemma input (g : 1 ≤ r) (w : r ≤ k) (a : #D+1 = k)
    (e : n = k-1+(k-r)) :
    Avoid (block D) r k true ∧ Avoid (block D) r k false := by
  constructor
  · intro S i z
    have l := card_union_add_card_inter S D
    have b : #(S ∪ D) ≤ n := by
      simpa using card_le_univ (S ∪ D)
    obtain ⟨U,q,y⟩ := exists_subset_card_eq (by omega : r ≤ #(S ∩ D))
    have h := z U (q.trans inter_subset_left) y
    exact of_decide_eq_true h (q.trans inter_subset_right)
  intro S i z
  have b : ¬ S ⊆ D := fun p => by have := card_le_card p; omega
  obtain ⟨x,j,t⟩ := not_subset.mp b
  obtain ⟨U,o,l,u⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr j)
    (show #{x} ≤ r by simpa) (by omega)
  have v : ¬ U ⊆ D := fun b => t (b (o (mem_singleton_self x)))
  have q := z U l u
  simp [block,v] at q

lemma blocks (g : 1 ≤ r) (w : r ≤ k) (e : n = k-1+(k-r)) :
    ∃ c : Finset (Fin n) → Bool,
      Avoid c r k true ∧ Avoid c r k false ∧
      ∀ b, ∃ D, #D+1 = k ∧ MonoOn r c D b := by
  have v : #(univ : Finset (Fin n)) = n := by simp
  obtain ⟨D,_,l⟩ := exists_subset_card_eq (show k-1 ≤ #(univ : Finset (Fin n)) by omega)
  have a : #D+1 = k := by omega
  have t := input g w a e
  refine ⟨_,t.1,t.2,?_⟩
  rintro (_|_)
  · refine ⟨D,a,?_⟩
    intro E u _
    simp [block,u]
  obtain ⟨R,i,j⟩ := exists_subset_card_eq (by omega : r-1 ≤ #D)
  have b : (Dᶜ ∪ R) ∩ D = R := by
    ext x
    simp only [mem_inter,mem_union,mem_compl]
    exact ⟨fun q => q.1.resolve_left (not_not.mpr q.2),fun q => ⟨.inr q,i q⟩⟩
  have f := card_union_add_card_inter (Dᶜ ∪ R) D
  rw [b,union_assoc,union_eq_right.mpr i,
    show Dᶜ ∪ D = univ by ext x; simp; exact (Classical.em _).symm] at f
  refine ⟨Dᶜ ∪ R,by omega,?_⟩
  intro E u p
  apply decide_eq_true
  intro z
  have h := card_le_card (subset_inter u z)
  rw [b] at h
  omega

#print axioms input
#print axioms blocks
end Bounds562.Step.Barrier
