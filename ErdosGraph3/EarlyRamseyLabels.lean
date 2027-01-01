import ErdosGraph3.EarlyRamseyPotential

/-!
# Recording a pair label alongside the triple signature

Every selected vertex gets one outgoing label. All its later
pairs belong to that graph. At the same time the colours of
triples with each earlier vertex are fixed on the new tail.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

lemma fiber {U : Type} (μ : Law V) (F : V → U) (S : Finset V) (D : Finset U)
    (m : 0 < mass μ S) (e : ∀ x ∈ S, F x ∈ D) :
    ∃ d ∈ D, ∃ T ⊆ S, mass μ S ≤ #D * mass μ T ∧ ∀ x ∈ T, F x = d := by
  let g := fun d => S.filter fun x => F x = d
  obtain ⟨x,a⟩ := inhabited m
  obtain ⟨d,j,v⟩ := exists_max_image D (fun d => mass μ (g d)) ⟨_,e x a⟩
  refine ⟨d,j,g d,filter_subset _ _,?_,fun y u => (mem_filter.mp u).2⟩
  calc
    _ = ∑ i ∈ D, mass μ (g i) := (sum_fiberwise_of_maps_to e μ.prob).symm
    _ ≤ ∑ _i ∈ D, mass μ (g d) := sum_le_sum v
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma choose_label [DecidableEq V] (μ : Law V) (x : V) (S : Finset V) (c : Finset V → Bool)
    (m : 0 < mass μ B) (e : ∀ y ∈ B, Seen Γ x y) :
    ∃ E ∈ Γ, ∃ U ⊆ B, mass μ B ≤ #Γ * (2:ℝ)^#S * mass μ U ∧
      (∀ y ∈ U, E.Adj x y) ∧
      ∀ Z ⊆ S, #Z = 1 → ∀ y ∈ U, ∀ z ∈ U,
        c (insert y (insert x Z)) = c (insert z (insert x Z)) := by
  unfold Seen at e
  choose! G h l using e
  let f := fun y => (G y,fun Z : S.powersetCard 1 => c (insert y (insert x Z.val)))
  obtain ⟨⟨E,g⟩,i,U,u,w,o⟩ := fiber μ f B
    (Γ ×ˢ (univ : Finset (S.powersetCard 1 → Bool))) m
    (fun y b => mem_product.mpr ⟨h y b,mem_univ _⟩)
  refine ⟨E,(mem_product.mp i).1,U,u,?_,?_,?_⟩
  · rw [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      card_powersetCard,Nat.choose_one_right] at w
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using w
  · intro y j
    have z : G y = E := congrArg Prod.fst (o y j)
    rw [←z]
    exact l y (u j)
  intro Z a b y j z k
  exact congrFun (congrArg Prod.snd ((o y j).trans (o z k).symm))
    ⟨Z,mem_powersetCard.mpr ⟨a,b⟩⟩

variable [LinearOrder V]

def Labelled (Γ : Finset (SimpleGraph V)) (S T : Finset V) : Prop :=
  ∀ x ∈ S, ∃ E ∈ Γ, ∀ y ∈ S ∪ T, x < y → E.Adj x y

omit [Fintype V] in
lemma Labelled.advance (w : Labelled Γ S T) (f : Rado.Stable 2 c S T)
    (v : x ∈ T) (e : U ⊆ T) {G : SimpleGraph V} (h : G ∈ Γ) (m : ∀ y ∈ U, G.Adj x y) :
    Labelled Γ (insert x S) U := by
  intro z a
  rcases mem_insert.mp a with rfl|g
  · refine ⟨G,h,?_⟩
    intro y j l
    rcases mem_union.mp j with i|i
    · rcases mem_insert.mp i with b|b
      · exact (l.ne b.symm).elim
      exact (lt_asymm l (f.order y b z v)).elim
    exact m y i
  obtain ⟨E,b,u⟩ := w z g
  refine ⟨E,b,fun y j => u y ?_⟩
  exact (union_subset (insert_subset (mem_union_right _ v) subset_union_left)
    (e.trans subset_union_right)) j

#print axioms choose_label
#print axioms Labelled.advance
end Bounds562.Early
