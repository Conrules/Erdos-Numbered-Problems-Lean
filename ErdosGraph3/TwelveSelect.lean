import ErdosGraph3.TwelveCore

/-!
# A choice of types and three simultaneous neighbourhood constraints

If no vertex outside the core admits a rich completion, give each
one a label close to its profile. The original labels of all core
vertices stay fixed. Three column vertices then have many common
candidates of any specified row type.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {d s e b q p r : ℕ}

theorem Core.assign [Fintype V] (h : Core c U s e) (hc : Balanced c d)
    (hs : s ≤ d) (hd : 12*(d-s+1)+42*(q-1) < d)
    (hr : r+(d-s+1)+12*q ≤ d) (hp : q^2 ≤ p*r)
    (he : e ≤ b) (hb : 13*(d-s+1)+144*p ≤ b) :
    (∃ x, x ∉ union U ∧ Rich (profile c U x) q) ∨
    ∃ τ, Correct U τ ∧ ∀ x, Close c U x (τ x) s b := by
  by_cases rich : ∃ x, x ∉ union U ∧ Rich (profile c U x) q
  · exact Or.inl rich
  right
  obtain ⟨σ,hσ⟩ := h.label
  have chooseA (x : V) : ∃ a, (x ∈ union U → a = σ x) ∧ Close c U x a s b := by
    by_cases hx : x ∈ union U
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      refine ⟨i,fun _ => (hσ _ _ hi).symm,fun j => ?_⟩
      exact (h.near _ _ hi j).trans (Nat.add_le_add_left he _)
    obtain ⟨i,hi⟩ := (h.margins hc x).near hd (fun hm => rich ⟨x,hx,hm⟩) hr hp
    refine ⟨i,fun h => (hx h).elim,fun j => ?_⟩
    exact hs.trans ((hi j).trans (Nat.add_le_add_left hb _))
  choose τ ha ht using chooseA
  exact ⟨τ,fun i x hx => (ha x (inside hx)).trans (hσ _ _ hx),ht⟩

theorem capacity {A B S : Finset V} {u v : ℕ}
    (ha : A ⊆ S) (hb : B ⊆ S) (h₁ : #S ≤ #A + u) (h₂ : #S ≤ #B + v) :
    #S ≤ #(A ∩ B) + (u+v) := by
  have := card_le_card (union_subset ha hb)
  have := card_union_add_card_inter A B
  omega

def common (c : V → V → I) (U : I → Finset V) (y : J → V) (v : J → I) (i : I) :=
  {x ∈ U i | ∀ j, y j ≠ x ∧ c (y j) x = L (v j) i}

theorem common_bound (h : Core c U s e) {v : J → I} {y : J → V}
    (h₀ : Close c U (y 0) (v 0) s b)
    (h₁ : Close c U (y 1) (v 1) s e) (h₂ : Close c U (y 2) (v 2) s e) (i : I) :
    s ≤ #(common c U y v i) + (b+2*e) := by
  let P (j : J) := pool c U (y j) i (L (v j) i)
  have sub (j : J) : P j ⊆ U i := filter_subset _ _
  have hP : P 0 ∩ (P 1 ∩ P 2) = common c U y v i := by
    ext x
    simp only [P,pool,common,mem_filter,mem_inter]
    constructor
    · rintro ⟨⟨hx,hx₀⟩,⟨_,hx₁⟩,_,hx₂⟩
      exact ⟨hx,by intro j; fin_cases j <;> assumption⟩
    · rintro ⟨hx,g⟩
      exact ⟨⟨hx,g 0⟩,⟨hx,g 1⟩,hx,g 2⟩
  have ma : #(U i) ≤ #(P 0) + b := by rw [h.size]; exact h₀ i
  have mb : #(U i) ≤ #(P 1) + e := by rw [h.size]; exact h₁ i
  have mc : #(U i) ≤ #(P 2) + e := by rw [h.size]; exact h₂ i
  have w := capacity (sub 0) (inter_subset_left.trans (sub 1)) ma
    (capacity (sub 1) (sub 2) mb mc)
  rwa [hP,h.size,← two_mul] at w

#print axioms Core.assign
#print axioms common_bound
end Bounds811.Twelve
