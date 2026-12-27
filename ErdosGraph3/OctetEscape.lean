import ErdosGraph3.OctetCap
import ErdosGraph3.OctetSingles

/-!
# Three colours linked outside a small exceptional set

Reserve cut capacity for the singleton components. Each time
one row leaves a three-point part, the opposite entry belongs to
the cut and is charged against its remaining capacity.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical
open SimpleGraph

variable {V : Type*} {d m : ℕ} {a b : V → I} {U : Finset V}
variable {G : SimpleGraph I}

def Joins (G : SimpleGraph I) (a b : V → I) (U : Finset V) :=
  ∀ z ∈ U, a z ≠ b z → G.Adj (a z) (b z)

def escape (a b : V → I) (U : Finset V) (B : Finset I) :=
  {z ∈ U | a z ∈ B ∧ b z ∉ B}

theorem reserve (h : Barrier G) (ha : cap a U d) (hb : cap b U d) (he : Joins G a b U)
    (hm : 8*d ≤ #U+m) {Y : Finset V} (hs : Y ⊆ sectionOf b U h.cut)
    (hd : Disjoint Y (sectionOf a U (isolated h))) :
    #Y + #(isolated h)*d ≤ #h.cut*d + #(ties a b U) + m := by
  have sub : Y ∪ sectionOf a U (isolated h) ⊆ sectionOf b U h.cut ∪ ties a b U := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact mem_union_left _ (hs hz)
    obtain ⟨hz,hi⟩ := mem_filter.mp hz
    by_cases hn : a z = b z
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hn⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨hz,isolated_neighbour h hi (he z hz hn)⟩)
  have hu := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd] at hu
  have := ha.lower hm (isolated h)
  have := hb.upper h.cut
  omega

theorem into_cut (h : Barrier G) (he : Joins G a b U)
    {B : Finset I} (ht : B ∈ h.parts) :
    escape a b U B ⊆ sectionOf b U h.cut := by
    intro z hz
    obtain ⟨hz,ha',hb'⟩ := mem_filter.mp hz
    have hn : a z ≠ b z := fun eq => hb' (eq ▸ ha')
    have hmem := h.separated _ ht _ ha' _ (he z hz hn)
    simp only [Finset.mem_union] at hmem
    exact mem_filter.mpr ⟨hz,hmem.resolve_left hb'⟩

theorem escape_away (h : Barrier G) {B : Finset I} (ht : B ∈ h.parts)
    (hw : #B = 3) :
    Disjoint (escape a b U B) (sectionOf a U (isolated h)) := by
    exact Finset.disjoint_left.mpr fun _ hz hy =>
      Finset.disjoint_left.mp (away h ht hw) (mem_filter.mp hz).2.1 (mem_filter.mp hy).2

def defects (a b : V → I) (U : Finset V) (s : ℕ) :=
  {z ∈ U | a z = b z ∨ side s (a z) ≠ side s (b z)}

theorem defect_total (a b : V → I) (U : Finset V) {B : Finset I} (h₃ : #B = 3) :
    ∃ s ∈ cuts, #(defects a b U s) ≤
      #(ties a b U) + #(escape a b U B) + #(escape b a U B) := by
  obtain ⟨s,hs,hv⟩ := pack_set B h₃
  have sub : defects a b U s ⊆ ties a b U ∪ (escape a b U B ∪ escape b a U B) := by
    intro z hz
    obtain ⟨hz,hu⟩ := mem_filter.mp hz
    rcases hu with hu|hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hu⟩)
    apply mem_union_right
    have ha' := hv (a z)
    have hb' := hv (b z)
    simp only [mem_union,escape,mem_filter,hz,true_and]
    cases hw : side s (a z) <;> cases ht' : side s (b z) <;> grind
  have h₄ := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (escape a b U B) (escape b a U B)
  exact ⟨s,hs,by omega⟩

#print axioms reserve
#print axioms defect_total
end Bounds811.Octet
