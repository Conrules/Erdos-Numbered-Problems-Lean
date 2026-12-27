import ErdosGraph3.OctetArray
import ErdosGraph3.OctetTrim

/-!
# A bound for different column sets on different row pairs

A common set U controls the frequency argument. Pair p may be
tested on a different set D p. Each missing column of U, each
missing incidence in a row of D p and twice each same-colour
column of D p are charged to the error for this pair.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {d : ℕ} {X : I → V → I} {U W : Finset V}
variable {a b : V → I}

theorem charge_cuts (hno : ∀ Y : Finset V, Frame ↥Y → False)
    (ha : ∀ i, cap (X i) U d) {A : I × I → ℕ}
    (hc : ∀ p ∈ pairs, ∃ s ∈ cuts, #(defects (X p.1) (X p.2) U s) ≤ A p) :
    8*#U ≤ 63*d + 8*(∑ p ∈ pairs, A p) := by
  have pick (p : I × I) : ∃ s, p ∈ pairs → s ∈ cuts ∧
      #(defects (X p.1) (X p.2) U s) ≤ A p := by
    by_cases hp : p ∈ pairs
    · obtain ⟨s,hs,he⟩ := hc p hp
      exact ⟨s,fun _ => ⟨hs,he⟩⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose u hu using pick
  have cost : #(removed X U u) ≤ ∑ p ∈ pairs, A p :=
    card_biUnion_le.trans (sum_le_sum fun p hp => (hu p hp).2)
  by_contra! bad
  have hm : 63*d < 8*#(U \ removed X U u) := by
    have := le_card_sdiff (t := U) (s := removed X U u)
    omega
  obtain ⟨F⟩ := trimmed_frame ha (u := u) (fun p hp => (hu p hp).1) hm
  exact hno _ F

def price (a b : V → I) (d : ℕ) (U W : Finset V) :=
  #(U \ W) + 2*#(ties a b W) + (8*d - #W)

theorem pay_pair (ha : cap a W d) (hb : cap b W d) (no : ¬Rainbow a b W)
    (low : price a b d U W < d) :
    ∃ s ∈ cuts, #(defects a b U s) ≤ price a b d U W := by
  unfold price at *
  have hm : 8*d ≤ #W + (8*d - #W) := by omega
  obtain ⟨s,hs,h⟩ := earn_cut ha hb (joins_shadow a b W) hm (by omega)
    (fun ⟨_,hp⟩ => no (from_perfect hp))
  have sub : defects a b U s ⊆ (U \ W) ∪ defects a b W s := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    by_cases hw : z ∈ W
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,he⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,hw⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  exact ⟨s,hs,by omega⟩

def total (X : I → V → I) (d : ℕ) (U : Finset V) (D : I × I → Finset V) :=
  ∑ p ∈ pairs, price (X p.1) (X p.2) d U (D p)

set_option maxHeartbeats 800000 in
theorem charge (hno : ∀ Y : Finset V, Frame ↥Y → False)
    (ha : ∀ i, cap (X i) U d) {D : I × I → Finset V}
    (hp : ∀ p ∈ pairs, cap (X p.1) (D p) d ∧ cap (X p.2) (D p) d ∧
      ¬Rainbow (X p.1) (X p.2) (D p)) :
    d ≤ 8 * ((8*d - #U) + total X d U D) := by
  by_contra! bad
  have low (p : I × I) (he : p ∈ pairs) :
      price (X p.1) (X p.2) d U (D p) < d := by
    have hu : price (X p.1) (X p.2) d U (D p) ≤ total X d U D := by
      unfold total
      exact single_le_sum (s := pairs) (f := fun p : I × I => price (X p.1) (X p.2) d U (D p)) (fun _ _ => Nat.zero_le _) he
    omega
  have ht := charge_cuts hno ha (A := fun p => price (X p.1) (X p.2) d U (D p))
    fun p he => pay_pair (hp p he).1 (hp p he).2.1 (hp p he).2.2 (low p he)
  unfold total at bad
  omega

#print axioms charge_cuts
#print axioms pay_pair
#print axioms charge
end Bounds811.Octet
