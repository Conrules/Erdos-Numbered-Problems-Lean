import ErdosGraph3.BooksSamples

/-!
# Repair before duplicating

Keep the union of the triangles whose three edges have no collision.
Any edge that survives has a supporting triangle, and at most one of
its original common neighbors is duplicated. Fixing a *single* witness
triangle for each edge suffices for the loss estimate.
-/

noncomputable section
namespace Bounds600
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r t : ℕ} {x y z : V} {S : Finset V}

def Clear (G : SimpleGraph V) (S : Finset V) (x y : V) :=
  G.Adj x y ∧ collision (common G x y) S = 0

theorem Clear.symm (h : Clear G S x y) : Clear G S y x := by
  have e : common G y x = common G x y := by ext; simp [and_comm]
  exact ⟨h.1.symm,e.symm ▸ h.2⟩

def repair (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := Clear G S x y ∧ ∃ z, Clear G S x z ∧ Clear G S y z
  symm := by
    constructor
    rintro a b ⟨ab,c,ac,bc⟩
    exact ⟨ab.symm,c,bc,ac⟩
  loopless := by
    constructor
    exact fun _ h => h.1.1.ne rfl

theorem repair_sub (G : SimpleGraph V) (S : Finset V) : repair G S ≤ G :=
  fun _ _ h => h.1.1

theorem common_sub {H : SimpleGraph V} (sub : H ≤ G) (x y : V) :
    common H x y ⊆ common G x y := by
  intro z hz
  exact common_mem.mpr ⟨sub (common_mem.mp hz).1,sub (common_mem.mp hz).2⟩

theorem Valid.repair (v : Valid G r) (S : Finset V) :
    Valid (Bounds600.repair G S) r := by
  refine valid_iff.mpr ?_
  rintro a b ⟨ab,c,ac,bc⟩
  refine ⟨card_pos.mpr ⟨c,common_mem.mpr ?_⟩,?_⟩
  · exact ⟨⟨ac,b,ab,bc.symm⟩,⟨bc,a,ab.symm,ac.symm⟩⟩
  · exact (card_le_card (common_sub (repair_sub G S) a b)).trans_lt (valid_iff.mp v ab.1).2

theorem Valid.duplicate (v : Valid G r) (S : Finset V) :
    Valid (copies (Bounds600.repair G S) S) (r+1) := by
  refine (v.repair S).copies_of_sparse S ?_
  intro a b h
  exact (card_le_card (inter_subset_inter (common_sub (repair_sub G S) a b)
    (Subset.refl S))).trans (no_collision.mp h.1.2)

theorem witness_loss (S : Finset V) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    (1+mark S x)*(1+mark S y) ≤
    4*(collision (common G x y) S + collision (common G x z) S +
       collision (common G y z) S) + (1+mark S x)*(1+mark S y)*arc (repair G S) x y := by
  by_cases good : (repair G S).Adj x y
  · simp [arc,good]
  have a : (1+mark S x)*(1+mark S y) ≤ 4 := by
    unfold mark
    split_ifs <;> decide
  have b : 0 < collision (common G x y) S + collision (common G x z) S +
      collision (common G y z) S := by
    by_contra! bad
    exact good ⟨⟨xy,by omega⟩,z,⟨xz,by omega⟩,⟨yz,by omega⟩⟩
  omega

def penalty (m t r : ℕ) := 12*(r-1).choose 2 * (m-2).choose (t-2)

theorem Valid.pair_loss (v : Valid G r) (ht : 2 ≤ t) (adj : G.Adj x y) :
    ∑ S ∈ samples V t, collision (common G x y) S ≤
      (r-1).choose 2 * (Fintype.card V-2).choose (t-2) := by
  have l := (valid_iff.mp v adj).2
  exact (collisions ht _).trans (Nat.mul_le_mul_right _
    (Nat.choose_le_choose 2 (by omega)))

theorem Valid.edge_loss (v : Valid G r) (ht : 2 ≤ t) (adj : G.Adj x y) :
    gross (Fintype.card V) t ≤ penalty (Fintype.card V) t r +
      ∑ S ∈ samples V t, (1+mark S x)*(1+mark S y)*arc (Bounds600.repair G S) x y := by
  obtain ⟨z,hz⟩ := card_pos.mp (valid_iff.mp v adj).1
  obtain ⟨xz,yz⟩ := common_mem.mp hz
  rw [← gross_sum ht adj.ne]
  apply (sum_le_sum fun S (_ : S ∈ samples V t) => witness_loss S adj xz yz).trans
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib]
  apply Nat.add_le_add_right
  have a := v.pair_loss ht adj
  have b := v.pair_loss ht xz
  have c := v.pair_loss ht yz
  unfold penalty
  rw [Nat.mul_assoc]
  omega

theorem partial_copies (r : ℕ) {m t : ℕ} (ht : 2 ≤ t) :
    gross m t * F m r ≤ penalty m t r * F m r + m.choose t * F (m+t) (r+1) := by
  obtain ⟨G,v,sz⟩ := extremizer m r
  have h := average (m := m+t) (samples (Fin m) t) id (repair G)
    (fun S _ => v.duplicate S)
    (fun S hs => by simp [sample_mem.mp hs])
    (fun _ _ a => v.edge_loss ht a)
  simpa [sz] using h

#print axioms partial_copies
end Bounds600
