import ErdosGraph3.StarColumns

/-!
# The lower example for arbitrary offsets up to q-1

Counting the points of the graph and the points in a column
gives simultaneous lower bounds for Ramsey numbers and
minimum-degree thresholds.
-/

noncomputable section
namespace Bounds552
open SimpleGraph
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] [Fintype K] {l k q : ℕ}

namespace Columns

theorem degree (f : Fin l ↪ Kˣ) (v : Vertex K l) :
    Fintype.card K - 1 ≤ (graph f).degree v := by
  have a : ∃ g : Kˣ → Vertex K l, Function.Injective g ∧ ∀ u, (graph f).Adj v (g u) := by
    cases v with
    | inl x =>
      refine ⟨fun u => .inl (u,(x.1 : K)*(u : K)-x.2),?_,?_⟩
      · exact fun i j e => congrArg Prod.fst (Sum.inl.inj e)
      · intro u
        change x.2 + ((x.1 : K)*(u : K)-x.2) = _
        exact add_sub_cancel _ _
    | inr i =>
      refine ⟨fun u => .inl (f i,(u : K)),?_,fun _ => rfl⟩
      exact fun i j e => Units.ext (congrArg Prod.snd (Sum.inl.inj e))
  obtain ⟨g,ig,hg⟩ := a
  let b : Kˣ → (graph f).neighborSet v := fun u => ⟨g u,hg u⟩
  have ib : Function.Injective b := fun i j e => ig (congrArg Subtype.val e)
  simpa only [Fintype.card_units,card_neighborSet_eq_degree] using
    Fintype.card_le_of_injective b ib

theorem example_graph (hk : k ≠ 0) (hq : q = 2^k) (hl : l < q) :
    ∃ G : SimpleGraph (Fin ((q-1)*q+l)), Thin G ∧ ∀ x, q-1 ≤ G.degree x := by
  let F := GaloisField 2 k
  let : Fintype F := Fintype.ofFinite F
  have sz : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card,hq]
    exact GaloisField.card 2 k hk
  have a : Fintype.card (Fin l) ≤ Fintype.card Fˣ := by
    rw [Fintype.card_fin,Fintype.card_units,sz]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le a
  have e : Fintype.card (Vertex F l) = (q-1)*q+l := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_units,sz]
  let i := (Fintype.equivFinOfCardEq e).symm
  let H := (graph f).comap i
  let j : H ≃g graph f := ⟨i,Iff.rfl⟩
  refine ⟨H,?_,?_⟩
  · intro x y a b ne xa ya xb yb
    exact i.injective (thin f (i.injective.ne ne) xa ya xb yb)
  · have aux (G : SimpleGraph (Fin ((q-1)*q+l))) (p : G ≃g graph f) (x) :
        q-1 ≤ G.degree x := by
      rw [← p.degree_eq]
      simpa only [sz] using degree f (p x)
    exact aux H j

end Columns

theorem column_threshold (hk : k ≠ 0) (hq : q = 2^k) (hl : l < q) :
    q ≤ force4 ((q-1)*q+l) := by
  obtain ⟨G,h,u⟩ := Columns.example_graph hk hq hl
  have b : 1 < q := by
    rw [hq]
    exact one_lt_pow₀ (by decide) hk
  have p : 0 < (q-1)*q+l := by
    have : 0 < q-1 := by omega
    positivity
  simpa only [Nat.sub_add_cancel b.le] using force4_lower (Fintype.card_fin _) p h u

theorem column_ramsey (hk : k ≠ 0) (hq : q = 2^k) (hl : l < q) :
    (q-1)*q+l+1 ≤ ramsey ((q-1)^2+l) := by
  obtain ⟨G,h,u⟩ := Columns.example_graph hk hq hl
  have e : (q-1)*q+l = (q-1)^2+l+(q-1) := by
    have : q-1+1 = q := by omega
    nlinarith
  have a := ramsey_lower ((Fintype.card_fin _).trans e) h u
  rw [← e] at a
  exact a

#print axioms column_threshold
#print axioms column_ramsey
end Bounds552
