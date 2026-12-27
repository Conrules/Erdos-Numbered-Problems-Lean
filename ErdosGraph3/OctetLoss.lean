import ErdosGraph3.OctetCharge

/-!
# Different forbidden columns at every pair

For a pair p start from W p and forbid the columns B p.
Each forbidden column costs at most two. One unit is for a
possible removal from the common set and the other is for a
possible extra deficit in the two-row analysis.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {d m t : ℕ} {X : I → V → I} {U W : Finset V}
variable {a b : V → I}

theorem cap.mono (ha : cap a W d) (hs : U ⊆ W) : cap a U d := by
  intro u
  exact (card_le_card (filter_subset_filter _ hs)).trans (ha u)

theorem price_le (a b : V → I) (hs : U ⊆ W) (hd : 8*d ≤ #W+t) (B : Finset V) :
    price a b d U (W \ B) ≤ 2*(#(ties a b W)+#B)+t := by
  have h₁ : U \ (W \ B) ⊆ B := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hz
    exact by_contra fun h => hv (mem_sdiff.mpr ⟨hs hu,h⟩)
  have h₂ : ties a b (W \ B) ⊆ ties a b W := filter_subset_filter _ sdiff_subset
  have := card_le_card h₁
  have := card_le_card h₂
  have := le_card_sdiff (t := W) (s := B)
  unfold price
  omega

def loss (X : I → V → I) (W : I × I → Finset V) :=
  ∑ p ∈ pairs, #(ties (X p.1) (X p.2) (W p))

def bans (B : I × I → Finset V) := ∑ p ∈ pairs, #(B p)

def Works (X : I → V → I) (W B : I × I → Finset V) :=
  ∃ p ∈ pairs, Rainbow (X p.1) (X p.2) (W p \ B p)

theorem forced (hno : ∀ Y : Finset V, Frame ↥Y → False)
    (ha : ∀ i, cap (X i) U d) (hm : 8*d ≤ #U+m) {W B : I × I → Finset V}
    (hw : ∀ p ∈ pairs, U ⊆ W p ∧ 8*d ≤ #(W p)+t ∧
      cap (X p.1) (W p) d ∧ cap (X p.2) (W p) d)
    (hd : 16 * (loss X W + bans B) + 224*t + 8*m < d) :
    Works X W B := by
  by_contra no
  let D := fun p => W p \ B p
  have he (p : I × I) (hp : p ∈ pairs) :
      cap (X p.1) (D p) d ∧ cap (X p.2) (D p) d ∧
        ¬Rainbow (X p.1) (X p.2) (D p) :=
    ⟨(hw p hp).2.2.1.mono sdiff_subset,(hw p hp).2.2.2.mono sdiff_subset,
      fun hr => no ⟨p,hp,hr⟩⟩
  have ht := charge hno ha he
  have cost : total X d U D ≤
      ∑ p ∈ pairs, (2*(#(ties (X p.1) (X p.2) (W p)) + #(B p)) + t) := by
    unfold total
    exact sum_le_sum fun p hp =>
      price_le _ _ (hw p hp).1 (hw p hp).2.1 (B p)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,pair_count] at cost
  unfold bans loss at hd
  omega

#print axioms price_le
#print axioms forced
end Bounds811.Octet
