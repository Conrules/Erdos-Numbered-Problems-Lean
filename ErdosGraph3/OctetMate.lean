import ErdosGraph3.OctetLabels

/-!
# The involution of a rainbow rectangle

Every rainbow two-row rectangle pairs the eight colours by a
fixed-point-free involution. Every odd part has a colour whose
partner is outside the part.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {a b : V → I} {Z : Finset V} {σ : I → I}

theorem key_swap (x y : I) : keyOf x y = keyOf y x := by
  simp only [keyOf,min_comm x y,max_comm x y]

theorem UsesAll.pairing (h : UsesAll a b Z) :
    ∃ σ : I → I, Function.Involutive σ ∧ (∀ x, x ≠ σ x) ∧
      ∀ x, keyOf x (σ x) ∈ pattern a b Z := by
  let f : (Z × Bool) ≃ I := Equiv.ofBijective _ h
  let τ (p : Z × Bool) := (p.1,!p.2)
  let σ (x : I) := f (τ (f.symm x))
  have step (p : Z × Bool) : σ (f p) = f (τ p) := by simp [σ]
  refine ⟨σ,?_,?_,?_⟩
  · intro x
    obtain ⟨p,rfl⟩ := f.surjective x
    simp [σ,τ]
  · intro x
    obtain ⟨⟨z,e⟩,rfl⟩ := f.surjective x
    rw [step]
    intro he
    have eq := congrArg Prod.snd (f.injective he)
    cases e <;> contradiction
  intro x
  obtain ⟨⟨z,e⟩,rfl⟩ := f.surjective x
  rw [step]
  refine mem_image.mpr ⟨z,z.property,?_⟩
  cases e
  · exact key_swap _ _
  rfl

theorem leaves_odd (hi : Function.Involutive σ) (hn : ∀ x, x ≠ σ x)
    (B : Finset I) (ho : Odd #B) : ∃ x ∈ B, σ x ∉ B := by
  by_contra! closed
  let L := B.filter fun x => x < σ x
  have eq : B = L ∪ L.image σ := by
    ext x
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (hn x) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      exact mem_union_right _ (mem_image.mpr ⟨σ x,
        mem_filter.mpr ⟨closed x hx,by rw [hi x]; exact h⟩,hi x⟩)
    intro hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_filter.mp hx).1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact closed _ (mem_filter.mp hy).1
  have dis : Disjoint L (L.image σ) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    have lt := (mem_filter.mp hx).2
    rw [hi y] at lt
    have ly : y < σ y := (mem_filter.mp hy').2
    exact lt.asymm ly
  have c := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_image_of_injective _ hi.injective] at c
  rw [Nat.odd_iff] at ho
  omega

#print axioms UsesAll.pairing
#print axioms leaves_odd
end Bounds811.Octet
