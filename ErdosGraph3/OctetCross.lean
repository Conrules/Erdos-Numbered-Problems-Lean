import ErdosGraph3.OctetMate
import ErdosGraph3.OctetBuckets

/-!
# Where a rejected label can occur

In the retained graph a Tutte barrier has at least two more
odd parts than cut vertices. A rejected label by itself allows
a perfect matching. Exactly two parts then use its two ends
as exits and all remaining parts use the cut.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {a b : V → I} {U : Finset V} {A : Finset Label}
variable {G : SimpleGraph I} {e : Label}

def Cross (h : Barrier G) (e : Label) :=
  ∃ B ∈ h.parts, ∃ C ∈ h.parts, B ≠ C ∧ e.1 ∈ B ∧ e.2 ∈ C

theorem equal_parts (h : Barrier G) {σ : I → I} (hi : Function.Involutive σ)
    (out : ∀ B ∈ h.parts, ∃ i ∈ B, σ i ∈ h.cut ∨ keyOf i (σ i) = e) :
    #h.parts = #h.cut+2 ∧ Cross h e := by
  have pick (B : Finset I) : ∃ i, B ∈ h.parts →
      i ∈ B ∧ (σ i ∈ h.cut ∨ keyOf i (σ i) = e) := by
    by_cases hb : B ∈ h.parts
    · obtain ⟨i,hb',he⟩ := out B hb
      exact ⟨i,fun _ => ⟨hb',he⟩⟩
    exact ⟨0,fun h => (hb h).elim⟩
  choose f hf using pick
  have inj : Set.InjOn f (↑h.parts) := by
    intro B hb C hc eq
    by_contra ne
    have u := (hf B hb).1
    rw [eq] at u
    exact disjoint_left.mp (h.apart hb hc ne) u (hf C hc).1
  let S := h.parts.image f
  let T := (h.cut.image σ) ∪ ({e.1,e.2} : Finset I)
  have sub : S ⊆ T := by
    intro i hu
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
    rcases (hf B hb).2 with hc|he
    · exact mem_union_left _ (mem_image.mpr ⟨σ (f B),hc,hi _⟩)
    apply mem_union_right
    rw [← he]
    rcases ordered (f B) (σ (f B)) with h|h <;> rw [h] <;> simp
  have c : #S = #h.parts := card_image_of_injOn inj
  have low := h.many
  have hsub := card_le_card sub
  have ht := card_union_le (h.cut.image σ) ({e.1,e.2} : Finset I)
  rw [card_image_of_injective _ hi.injective] at ht
  have hp : #({e.1,e.2} : Finset I) ≤ 2 := (card_insert_le _ _).trans (by simp)
  change #T ≤ _ at ht
  have eq := eq_of_subset_of_card_le sub (by omega)
  have ne : e.1 ≠ e.2 := by
    intro h
    have h₁ : #({e.1,e.2} : Finset I) = 1 := by simp [h]
    omega
  have h₁ : e.1 ∈ S := eq.symm ▸ (mem_union_right (h.cut.image σ) (mem_insert_self _ _))
  have h₂ : e.2 ∈ S := by rw [eq]; exact mem_union_right _ (by simp)
  obtain ⟨B,hb,eb⟩ := mem_image.mp h₁
  obtain ⟨C,hc,ec⟩ := mem_image.mp h₂
  refine ⟨by omega,B,hb,C,hc,?_,eb ▸ (hf B hb).1,ec ▸ (hf C hc).1⟩
  exact fun h => ne (eb.symm.trans ((congrArg f h).trans ec))

theorem rejected_cross (h : Barrier (shadow a b (inside a b U A)))
    (ho : ∀ B ∈ h.parts, Odd #B)
    (hw : Witness (wt a b U) (bad a b U) A e) :
    #h.parts = #h.cut+2 ∧ Cross h e := by
  obtain ⟨E,⟨Z,hZ,rfl⟩,_,hs,_⟩ := hw
  obtain ⟨hu,_,bij⟩ := mem_copies.mp hZ
  obtain ⟨σ,hi,hn,hp⟩ := bij.pairing
  refine equal_parts h hi ?_
  intro B hb
  obtain ⟨i,hb',out⟩ := leaves_odd hi hn B (ho B hb)
  refine ⟨i,hb',?_⟩
  rcases mem_insert.mp (hs (hp i)) with eq|hem
  · exact Or.inr eq
  obtain ⟨z,hz,hl⟩ := mem_image.mp (hp i)
  have hadj : (shadow a b (inside a b U A)).Adj i (σ i) := by
    refine ⟨hn i,z,mem_filter.mpr ⟨hu hz,hl.symm ▸ hem⟩,?_⟩
    rcases key_or hl with ⟨r,s⟩|⟨r,s⟩
    · rw [r,s]
    rw [r,s]
    exact Sym2.eq_swap
  have hit := h.separated B hb i hb' _ hadj
  simp only [mem_union] at hit
  exact Or.inl (hit.resolve_left out)

#print axioms equal_parts
#print axioms rejected_cross
end Bounds811.Octet
