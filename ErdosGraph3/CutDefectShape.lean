import ErdosGraph3.ForcingEndpoint

/-!
# Recognizing cuts with at most one missing edge

For two subgraphs of cuts with the same shore sizes, if the
two edge counts coincide and at most one cross edge is missing,
then the two graphs are isomorphic. The proof uses a change
of labels followed by the edge transitivity of the cut.
-/

noncomputable section
namespace Bounds766.Cut
open Finset SimpleGraph
open scoped ENat
open scoped Classical

variable {k l n a b : ℕ} {H K : SimpleGraph (Fin k)} {A B : Finset (Fin k)}

/-- The pattern lies in a cut with a vertices on its named side. -/
def Shape (H : SimpleGraph (Fin k)) (a : ℕ) : Prop :=
  ∃ A, #A = a ∧ H ≤ across A

lemma complement (h : H ≤ across A) : H ≤ across Aᶜ := by
  intro x y e
  simpa only [across,mem_compl,not_not,or_comm] using h e

lemma move (s : #A = #B) : ∃ i : Fin k ↪ Fin k, (across A).map i ≤ across B := by
  have t : #Aᶜ = #Bᶜ := by rw [card_compl,card_compl,s]
  let e := Fintype.equivOfCardEq (show Fintype.card A = Fintype.card B by simp [s])
  let d := Fintype.equivOfCardEq (show Fintype.card (Aᶜ : Finset (Fin k)) =
      Fintype.card (Bᶜ : Finset (Fin k)) by rwa [Fintype.card_coe,Fintype.card_coe])
  let f : Fin k → Fin k := fun x =>
    if h : x ∈ A then e ⟨x,h⟩ else d ⟨x,mem_compl.mpr h⟩
  have mem (x : Fin k) : f x ∈ B ↔ x ∈ A := by
    dsimp [f]
    split
    next h => exact iff_of_true (e ⟨x,h⟩).property h
    next h => exact iff_of_false (mem_compl.mp (d ⟨x,mem_compl.mpr h⟩).property) h
  have inj : Function.Injective f := by
    intro x y q
    have z : x ∈ A ↔ y ∈ A := by rw [← mem,← mem y,q]
    by_cases h : x ∈ A
    · simp only [f,dif_pos h,dif_pos (z.mp h)] at q
      exact congrArg Subtype.val (e.injective (Subtype.ext q))
    simp only [f,dif_neg h,dif_neg (mt z.mpr h)] at q
    exact congrArg Subtype.val (d.injective (Subtype.ext q))
  refine ⟨⟨f,inj⟩,(map_le_iff_le_comap _ _ _).mpr ?_⟩
  intro x y q
  change (across B).Adj (f x) (f y)
  simpa only [across,mem] using q

lemma iso_of_copy (v : H ⊑ K) (u : K.edgeSet.ncard ≤ H.edgeSet.ncard) :
    Nonempty (H ≃g K) := by
  obtain ⟨i,h⟩ := isContained_iff_exists_le_comap.mp v
  have t := (map_le_iff_le_comap i _ _).mpr h
  have e : K.edgeSet.ncard ≤ (H.map i).edgeSet.ncard := by
    rwa [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective]
  let f := Equiv.ofBijective i ((Fintype.bijective_iff_injective_and_card i).mpr
    ⟨i.injective,rfl⟩)
  rw [← no_loss t e]
  exact ⟨Iso.map f H⟩

lemma Shape.capacity (h : Shape H a) : H.edgeSet.ncard ≤ a*(k-a) := by
  obtain ⟨A,rfl,u⟩ := h
  have c := copy_edges (IsContained.of_le u)
  rwa [across_size,card_compl,Fintype.card_fin] at c

lemma Shape.rigid (s : Shape H a) (t : Shape K a)
    (w : H.edgeSet.ncard = K.edgeSet.ncard)
    (d : a*(k-a) ≤ K.edgeSet.ncard+1) : Nonempty (H ≃g K) := by
  obtain ⟨A,rfl,u⟩ := s
  obtain ⟨B,b,v⟩ := t
  obtain ⟨i,x⟩ := move b.symm
  have z := (map_monotone i u).trans x
  have p : H ⊑ H.map i := isContained_iff_exists_le_comap.mpr
    ⟨i,(map_le_iff_le_comap i _ _).mp le_rfl⟩
  apply iso_of_copy _ w.ge
  apply p.trans
  have size : (across B).edgeSet.ncard = #A*(k-#A) := by
    rw [across_size,card_compl,b,Fintype.card_fin]
  rcases z.eq_or_lt with g|g
  · have l : (across B).edgeSet.ncard ≤ K.edgeSet.ncard := by
      rw [← g,edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective,w]
    exact IsContained.of_le (g.le.trans (no_loss v l).ge)
  exact across_survives g K v (size.le.trans d)

#print axioms Shape.capacity
#print axioms Shape.rigid
#print axioms complement
#print axioms move
#print axioms iso_of_copy
end Bounds766.Cut
