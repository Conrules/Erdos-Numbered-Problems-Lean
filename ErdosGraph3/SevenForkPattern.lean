import ErdosGraph3.SevenCubePattern

/-!
# An upper witness for seven vertices and ten edges

Start with K₂,₄ and add a seventh vertex joined to two of the
four. If two common neighbours a,b of x,y have a third common
neighbour z, then at most three common neighbours of x,y other
than z are possible without creating the pattern.
-/

noncomputable section
namespace Bounds766.Fork
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c d x y z u v w : V}

variable [Fintype V] {A B : Finset V}

def fork : SimpleGraph (Fin 7) :=
  edge 0 2 ⊔ edge 1 2 ⊔ edge 0 3 ⊔ edge 1 3 ⊔ edge 0 4 ⊔
    edge 1 4 ⊔ edge 0 5 ⊔ edge 1 5 ⊔ edge 2 6 ⊔ edge 3 6

lemma fork_size : fork.edgeSet.ncard = 10 := by
  let E : Finset (Sym2 (Fin 7)) :=
    {s(0,2),s(1,2),s(0,3),s(1,3),s(0,4),s(1,4),s(0,5),s(1,5),s(2,6),s(3,6)}
  have h : fork.edgeSet = (E : Set (Sym2 (Fin 7))) := by
    simp only [fork,edgeSet_sup]
    repeat rw [edgeSet_edge_of_ne (by decide)]
    ext e
    simp only [Set.mem_union,Set.mem_singleton_iff,mem_coe,E,mem_insert,mem_singleton]
    tauto
  rw [h,Set.ncard_coe_finset]
  decide

set_option maxHeartbeats 550000 in
theorem copy (xy : x ≠ y) (ab : a ≠ b)
    (ha : a ∈ joint G x y) (hb : b ∈ joint G x y)
    (hz : z ∈ joint G a b) (zx : z ≠ x) (zy : z ≠ y)
    (hc : c ∈ (((joint G x y).erase z).erase a).erase b)
    (hd : d ∈ (((joint G x y).erase z).erase a).erase b) (cd : c ≠ d) :
    fork ⊑ G := by
  obtain ⟨cb,ca,cz,xc,yc⟩ := (show c ≠ b ∧ c ≠ a ∧ c ≠ z ∧ G.Adj x c ∧ G.Adj y c by
    simpa only [mem_erase,mem_joint] using hc)
  obtain ⟨db,da,dz,xd,yd⟩ := (show d ≠ b ∧ d ≠ a ∧ d ≠ z ∧ G.Adj x d ∧ G.Adj y d by
    simpa only [mem_erase,mem_joint] using hd)
  obtain ⟨xa,ya⟩ := mem_joint.mp ha
  obtain ⟨xb,yb⟩ := mem_joint.mp hb
  obtain ⟨az,bz⟩ := mem_joint.mp hz
  let f : Fin 7 → V := ![x,y,a,b,c,d,z]
  have inj : Function.Injective f := by
    have a₀ := xa.ne
    have a₁ := ya.ne
    have b₀ := xb.ne
    have b₁ := yb.ne
    have c₀ := xc.ne
    have c₁ := yc.ne
    have d₀ := xd.ne
    have d₁ := yd.ne
    have z₀ := az.ne
    have z₁ := bz.ne
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,inj⟩,?_⟩
  simp only [fork,sup_le_iff,edge_le_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨.inr xa,.inr ya⟩,.inr xb⟩,.inr yb⟩,.inr xc⟩,.inr yc⟩,
    .inr xd⟩,.inr yd⟩,.inr az⟩,.inr bz⟩

theorem erase_le (no : ¬fork ⊑ G) (xy : x ≠ y) (ab : a ≠ b)
    (ha : a ∈ joint G x y) (hb : b ∈ joint G x y)
    (hz : z ∈ joint G a b) (zx : z ≠ x) (zy : z ≠ y) :
    #((joint G x y).erase z) ≤ 3 := by
  by_contra! h
  have u := pred_card_le_card_erase (s := (joint G x y).erase z) (a := a)
  have v := pred_card_le_card_erase (s := ((joint G x y).erase z).erase a) (a := b)
  obtain ⟨c,d,hc,hd,cd⟩ := one_lt_card_iff.mp
    (show 1 < #((((joint G x y).erase z).erase a).erase b) by omega)
  exact no (copy xy ab ha hb hz zx zy hc hd cd)

#print axioms fork_size
#print axioms copy
#print axioms erase_le
end Bounds766.Fork
