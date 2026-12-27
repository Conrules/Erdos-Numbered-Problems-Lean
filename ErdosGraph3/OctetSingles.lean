import ErdosGraph3.OctetTutte

/-!
# Singleton components pay for the cut

On eight points a Tutte obstruction has at least as many singleton
parts as vertices in the cut. If it has no three-point part then
there must be strictly more singleton parts than cut vertices.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open SimpleGraph
open scoped Classical
variable {G : SimpleGraph I} (h : Barrier G)

def singles := h.parts.filter fun B => #B = 1
def isolated := (singles h).biUnion id

theorem isolated_card : #(isolated h) = #(singles h) := by
  have hd : (↑(singles h) : Set (Finset I)).PairwiseDisjoint id :=
    fun _ hb _ hc ne => h.apart (mem_filter.mp hb).1 (mem_filter.mp hc).1 ne
  rw [isolated,card_biUnion hd]
  have e := sum_congr (s₁ := singles h) rfl
    (fun B hb => show #(id B) = 1 from (mem_filter.mp hb).2)
  rw [e]
  simp

theorem isolated_neighbour {i j : I} (hi : i ∈ isolated h) (he : G.Adj i j) :
    j ∈ h.cut := by
  obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
  obtain ⟨hb,hu⟩ := mem_filter.mp hb
  have hj := h.separated B hb i hi j he
  simp only [Finset.mem_union] at hj
  rcases hj with hj|hj
  · exact (he.ne (card_le_one.mp hu.le i hi j hj)).elim
  exact hj

theorem away {B : Finset I} (hb : B ∈ h.parts) (hs : #B = 3) :
    Disjoint B (isolated h) := by
  apply Finset.disjoint_left.mpr
  intro i hi hu
  obtain ⟨C,hc,hj⟩ := mem_biUnion.mp hu
  obtain ⟨hc,ht⟩ := mem_filter.mp hc
  have ne : B ≠ C := fun eq => by subst C; omega
  exact Finset.disjoint_left.mp (h.apart hb hc ne) hi hj

theorem part_size_bound {k : ℕ} (hk : 1 ≤ k)
    (ht : ∀ B ∈ h.parts, #B = 1 ∨ k ≤ #B) :
    k*(#h.cut+2) + #h.cut ≤ 8 + (k-1)*#(isolated h) := by
  have sub : h.parts.biUnion id ⊆ h.cutᶜ := by
    intro i hi
    obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
    exact mem_compl.mpr (Finset.disjoint_left.mp (h.off B hb) hi)
  have hs := card_le_card sub
  rw [card_biUnion h.apart,card_compl,Fintype.card_fin] at hs
  have hh := card_le_univ h.cut
  rw [Fintype.card_fin] at hh
  have each (B : Finset I) (hb : B ∈ h.parts) :
      k ≤ #(id B) + (if #B = 1 then k-1 else 0) := by
    rcases ht B hb with he|he <;> simp only [id] <;> split <;> omega
  have sum := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at sum
  rw [isolated_card,mul_comm (k-1),mul_comm k]
  unfold singles
  have hm := Nat.mul_le_mul_right k h.many
  omega

theorem pay_cut (ho : ∀ B ∈ h.parts, Odd #B) : #h.cut ≤ #(isolated h) := by
  have H (B) (hb : B ∈ h.parts) : #B = 1 ∨ 3 ≤ #B := by
    have := Nat.odd_iff.mp (ho B hb)
    omega
  have := part_size_bound h (by decide : 1 ≤ 3) H
  omega

theorem find_three (ho : ∀ B ∈ h.parts, Odd #B) (hq : #(isolated h) ≤ #h.cut) :
    ∃ B ∈ h.parts, #B = 3 := by
  by_contra! none
  have H (B) (hb : B ∈ h.parts) : #B = 1 ∨ 5 ≤ #B := by
    have := Nat.odd_iff.mp (ho B hb)
    have := none B hb
    omega
  have := part_size_bound h (by decide : 1 ≤ 5) H
  omega

#print axioms isolated_neighbour
#print axioms pay_cut
#print axioms find_three
end Bounds811.Octet
