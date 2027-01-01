import ErdosGraph3.LocalBicliqueFive

/-!
# Biclique containment

Translate a cap on common neighbours to ordinary subgraph
containment. The argument applies to all positive part sizes.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open Bounds87 (graphRamsey avoid_lower hit_upper)

abbrev Biclique (p : ℕ) := completeBipartiteGraph (Fin 2) (Fin p)
abbrev R2 (p k : ℕ) := graphRamsey (Biclique p) (completeGraph (Fin k))

variable [Fintype V]

theorem forbid (h : Cap G p) : ¬ Biclique p ⊑ G := by
  rintro ⟨f⟩
  let l := f.toHom (Sum.inl 0)
  let r := f.toHom (Sum.inl 1)
  let a (i : Fin p) := f.toHom (Sum.inr i)
  have v : l ≠ r := f.injective.ne (by simp)
  have w : Function.Injective a := fun _ _ e => Sum.inr.inj (f.injective e)
  have b : univ.image a ⊆ near G univ l ∩ near G univ r := by
    intro z i
    obtain ⟨u,_,rfl⟩ := mem_image.mp i
    exact mem_inter.mpr
      ⟨mem_near.mpr ⟨mem_univ _,f.toHom.map_rel' (by simp [Biclique,completeBipartiteGraph])⟩,
       mem_near.mpr ⟨mem_univ _,f.toHom.map_rel' (by simp [Biclique,completeBipartiteGraph])⟩⟩
  have d := (card_le_card b).trans_lt (h v univ)
  rw [card_image_of_injective _ w,card_univ,Fintype.card_fin] at d
  exact d.false

theorem of_free (h : ¬ Biclique (p+1) ⊑ G) : Cap G (p+1) := by
  intro x y e S
  have f := Bounds159.Weight.pair_of_biclique h e
  have a (z : V) : near G S z ⊆ G.neighborFinset z :=
    fun w i => (G.mem_neighborFinset _ _).mpr (mem_near.mp i).2
  exact Nat.lt_succ_of_le ((card_le_card (inter_subset_inter (a x) (a y))).trans f)

theorem cap_iff : Cap G (p+1) ↔ ¬ Biclique (p+1) ⊑ G :=
  ⟨forbid,of_free⟩
#print axioms forbid
#print axioms of_free
#print axioms cap_iff
end Bounds667.Pair
