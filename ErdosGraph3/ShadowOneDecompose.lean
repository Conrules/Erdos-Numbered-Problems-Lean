import ErdosGraph3.ShadowOneInsert

/-!
# Decomposition into trimmable blocks

Maximize a block by admitting edges with at least two
contacts. Every remaining edge then meets the whole block
in at most one vertex. Continue by strong induction.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

theorem block (a : Sparse H h k) (p : E ⊆ H) (z : Safe H E h k) (m : e ∈ E) :
    ∃ S ⊆ E, e ∈ S ∧ (∃ T, Shrink S (h+2) 1 T) ∧
      ∀ g ∈ E \ S, #(points S ∩ g) ≤ 1 := by
  obtain ⟨x,u,B,b,n⟩ := z m
  let Z := E.powerset.filter (fun S =>
    e ∈ S ∧ Window H B S h k x ∧ ∃ T, Shrink S (h+2) 1 T)
  have i : ({e} : Finset (Finset V)) ∈ Z := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),
      mem_singleton_self _,seed a b (p m) u n,_,single (a.shape.size (p m)) u⟩
  obtain ⟨S,y,t⟩ := exists_max_image Z card ⟨_,i⟩
  obtain ⟨v,j,q,s⟩ := mem_filter.mp y
  have r := mem_powerset.mp v
  refine ⟨S,r,j,s,?_⟩
  intro g w
  obtain ⟨l,d⟩ := mem_sdiff.mp w
  by_contra! c
  have k1 : insert g S ∈ Z := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset l r),
    mem_insert_of_mem j,grow a b q s (p l) d c⟩
  have k2 := t _ k1
  rw [card_insert_of_notMem d] at k2
  omega

theorem trim_all (a : Sparse H h k) (p : E ⊆ H) (z : Safe H E h k) :
    ∃ T, Shrink E (h+2) 1 T := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases u : E.Nonempty
    · obtain ⟨e,m⟩ := u
      obtain ⟨S,j,n,⟨T,t⟩,q⟩ := block a p z m
      obtain ⟨R,r⟩ := ih (E \ S) (sdiff_ssubset j ⟨e,n⟩) (sdiff_subset.trans p)
        (fun _ i => z (sdiff_subset i))
      rw [← union_sdiff_of_subset j]
      refine glue t r disjoint_sdiff_self_left.symm ?_
      intro f i g l
      have b : T f ⊆ points S := fun _ w => in_union i (t.sub i w)
      exact (card_le_card (inter_subset_inter b (r.sub l))).trans (q g l)
    · refine ⟨id,?_,?_,?_⟩ <;> intro f <;> intros <;> exact (u ⟨f,by assumption⟩).elim

#print axioms block
#print axioms trim_all
end Bounds1178.Single
