import ErdosGraph3.SevenRowsNine

/-!
# Testing two different hosts at (7,9)

A fixed pattern below the proposed threshold must be bipartite.
A K₂,₃-free host then forces it to contain the punctured cube.
A second host excludes that possibility. The two hosts need
only have at most n vertices, and isolated padding is harmless.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares Bounds766.FieldGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {J : SimpleGraph W}
  {A B S T : Finset V} {a b c d u v w x y z : V} {n k l m : ℕ}

omit [Fintype V] [Fintype W] in
theorem reflect_copy {L : Type*} {H : SimpleGraph L}
    (active : ∀ a, ∃ b, H.Adj a b) (i : V ↪ W) (c : H ⊑ G.map i) : H ⊑ G := by
  obtain ⟨f⟩ := c
  have p (a : L) : ∃ v, i v = f a := by
    obtain ⟨b,e⟩ := active a
    obtain ⟨x,_,_,t,_⟩ := (map_adj i G _ _).mp (f.toHom.map_rel' e)
    exact ⟨x,t⟩
  choose v hv using p
  have inj : Function.Injective v := by
    intro a b h
    exact f.injective ((hv a).symm.trans ((congrArg i h).trans (hv b)))
  apply isContained_iff_exists_le_comap.mpr
  refine ⟨⟨v,inj⟩,?_⟩
  intro a b h
  obtain ⟨x,y,t,x₁,y₁⟩ := (map_adj i G _ _).mp (f.toHom.map_rel' h)
  rw [i.injective (x₁.trans (hv a).symm),i.injective (y₁.trans (hv b).symm)] at t
  exact t

lemma corner_active (a : Fin 7) : ∃ b, corner.Adj a b := by
  refine ⟨(![1,0,0,0,1,1,2] : Fin 7 → Fin 7) a,?_⟩
  fin_cases a <;> simp [corner,edge_adj]

theorem corner_lower (no : ¬corner ⊑ G) (v : Fintype.card V ≤ n) :
    G.edgeSet.ncard ≤ extremalNumber n corner := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n) by simpa using v)
  have t : corner.Free (G.map i) := fun c => no (reflect_copy corner_active i c)
  have h := free_le t
  rwa [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective] at h

open scoped ENat

theorem fixed_nine_lower (u : m ≤ n^2/4)
    (s : Sparse G) (v : Fintype.card V ≤ n) (e : m ≤ G.edgeSet.ncard)
    (c : m ≤ extremalNumber n corner) : (m : ℕ∞) ≤ minExtremalNumber n 7 9 := by
  obtain ⟨L,t,f⟩ := s.extend v
  apply all_patterns
  intro H h
  by_contra! bad
  have copy : H ⊑ L := by
    by_contra no
    have p := free_le (show H.Free L from no)
    omega
  have r := punctured_of_sparse (Fintype.card_fin 7) (t.of_copy copy)
    (bipartite_of_fit (bad.trans_le u)) h.ge
  exact bad.not_ge (c.trans r.extremalNumber_le)

#print axioms reflect_copy
#print axioms corner_lower
#print axioms fixed_nine_lower
end Bounds766.Seven
