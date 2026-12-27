import ErdosGraph3.TwelveAssign
import ErdosGraph3.TwelveForget

/-!
# A partition forced by few rainbow copies

If there are at most B*d⁶ unlabelled copies, the two counts
bound the number of exceptional vertices by 144*B*F⁶, and force
a linear error budget between the new groups. An exceptional
vertex is allowed an arbitrary new type.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d m t q k B F : ℕ}


theorem discard (hc : Balanced c d) (τ : V → I) (P : Finset V) [Nonempty V] :
    #(errors c τ) ≤ #(arcs Pᶜ Pᶜ (crossWrong c τ)) + 2*#P*(12*d+1) := by
  have sub : errors c τ ⊆ arcs Pᶜ Pᶜ (crossWrong c τ) ∪
      (P ×ˢ univ ∪ univ ×ˢ P) := by
    rintro ⟨x,y⟩ h
    by_cases hx : x ∈ P
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨hx,mem_univ _⟩))
    by_cases hy : y ∈ P
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _,hy⟩))
    exact mem_union_left _ (in_arcs.mpr
      ⟨mem_compl.mpr hx,mem_compl.mpr hy,(in_arcs.mp h).2.2⟩)
  have hs := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [card_product,card_product,card_univ,hc.order x,Fintype.card_fin] at hs
  linarith only [hs]

def allowance (B F : ℕ) := 144*B*F^6

theorem compare_counts (hd : 0 < d) (hf : d ≤ F*k) {p w : ℕ}
    (hp : p*k^6 ≤ 144*(B*d^6)) (hw : w*k^5 ≤ 144*(B*d^6)) :
    p ≤ allowance B F ∧ w ≤ allowance B F*d := by
  have hF : 1 ≤ F := Nat.pos_of_mul_pos_right (hd.trans_le hf)
  have h₁ := Nat.pow_le_pow_left hf 6
  have h₂ := Nat.pow_le_pow_left hf 5
  rw [mul_pow] at h₁ h₂
  unfold allowance
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hd (n := 6))
    linarith only [Nat.mul_le_mul_left p h₁,Nat.mul_le_mul_left (F^6) hp]
  have ht : F^5 ≤ F^6 := Nat.pow_le_pow_right hF (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hd (n := 5))
  linarith only [Nat.mul_le_mul_left w h₂,Nat.mul_le_mul_left (F^5) hw,
    Nat.mul_le_mul_left (144*B*d^6) ht]

theorem Spread.stable [Nonempty V] (h : Spread c U m t) (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (ht : 2*shortage U d ≤ d)
    (hs : Steps m t q k) (hq : 2*(12+48*(q-1)) < d)
    (hg : 2*stage m t (stage m t (stage m t k)) ≤ d) (hf : d ≤ F*k)
    (hr : number c ≤ B*d^6) :
    ∃ τ : V → I, (∀ i, #(group τ i) ≤ 2*d+allowance B F) ∧
      #(errors c τ) ≤ 27*allowance B F*d := by
  let P := pivots c U q
  obtain ⟨τ,hτ⟩ := follow_assignment hc hu ht hq
  have hd : 0 < d := by omega
  have start (i) : stage m t (stage m t (stage m t k)) ≤ #(U i) := by
    have := half_group ht i
    omega
  have hl : labelled c ≤ 144*(B*d^6) := by
    rw [forget_labels]
    exact Nat.mul_le_mul_left _ hr
  have hp := (h.pivot_count hc hs start).trans hl
  have hw := (h.error_count hc hs (τ := τ) (A := Pᶜ) (fun x hx => (hτ x hx).1)).trans hl
  obtain ⟨small,few⟩ := compare_counts hd hf hp hw
  refine ⟨τ,fun i => (group_cap hc ht hd hτ i).trans (Nat.add_le_add_left small _),?_⟩
  have hi : 2*#P*(12*d+1) ≤ 26*allowance B F*d := by
    have h₁ : #P*(12*d+1) ≤ allowance B F*(13*d) := Nat.mul_le_mul small (by omega)
    linarith only [h₁]
  linarith only [discard hc τ P,few,hi]

#print axioms compare_counts
#print axioms Spread.stable
end Bounds811.Twelve
