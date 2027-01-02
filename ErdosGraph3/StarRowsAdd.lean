import ErdosGraph3.StarRowsClosed

/-!
# One additional neighbour throughout the construction

Closed sets of rows permit the addition of the d column
poles. This raises the minimum degree from d to d+1.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

open Plane
variable {K : Type} [Field K] [Fintype K] {n m k q d N r : ℕ} {A S : Finset K} {P : Finset (Point K)}

def attached (A S : Finset K) := (core A S).disjSum A

theorem raised (c : Covers A S) (v : Closed S) (z : ↥(attached A S)) :
    #A+1 ≤ (Plane.restrict (attached A S)).degree z := by
  let G := Plane.restrict (attached A S)
  rcases z with ⟨x|y,j⟩
  · have i : x ∈ core A S := inl_mem_disjSum.mp j
    let u : ↥(attached A S) := ⟨.inl x,j⟩
    let g : Option ↥A → Vertex K
      | none => extra A x
      | some a => .inl (pick x a.val)
    have t : Function.Injective g := by
      rintro (_|a) (_|b) e
      · rfl
      · exact (extra_distinct c b.property e).elim
      · exact (extra_distinct c a.property e.symm).elim
      exact congrArg some (pick_inj c x (Sum.inl.inj e))
    have a (p : Option ↥A) : g p ∈ attached A S ∧ (graph K).Adj (.inl x) (g p) := by
      rcases p with _|p
      · exact extra_closed v i
      exact ⟨inl_mem_disjSum.mpr (pick_mem c _ p.property),pick_adj c _ p.property⟩
    let f : Option ↥A → G.neighborSet u := fun p => ⟨⟨g p,(a p).1⟩,(a p).2⟩
    have b : Function.Injective f := fun _ _ e =>
      t (congrArg Subtype.val (congrArg Subtype.val e))
    simpa only [Fintype.card_option,Fintype.card_coe,card_neighborSet_eq_degree]
      using Fintype.card_le_of_injective f b
  have i : y ∈ A := inr_mem_disjSum.mp j
  let u : ↥(attached A S) := ⟨.inr y,j⟩
  have a (t : K) : Sum.inl (y,t) ∈ attached A S :=
    inl_mem_disjSum.mpr (mem_union_left _ (mem_product.mpr ⟨i,mem_univ _⟩))
  let g : K → G.neighborSet u := fun t => ⟨⟨.inl (y,t),a t⟩,⟨by simp [u],rfl⟩⟩
  have w : Function.Injective g := fun _ _ e =>
    congrArg Prod.snd (Sum.inl.inj (congrArg Subtype.val (congrArg Subtype.val e)))
  have h : #A+1 ≤ Fintype.card K := by
    rw [← card_insert_of_notMem c.1]
    exact card_le_univ _
  simpa only [card_neighborSet_eq_degree] using
    h.trans (Fintype.card_le_of_injective g w)
#print axioms raised
end Bounds552.Rows
