import ErdosGraph3.SevenCubePattern

/-!
# Two high-codegree pairs at a centre

In a graph avoiding the corner, three distinct vertices
have at most three common neighbours. For a fixed centre x,
two high-codegree pairs ab and ac with a nonadjacent to b,c
have a further restriction. If bc has another witness, every
witness for ab is adjacent to c.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

lemma triple_bound (no : ¬corner ⊑ G) (abc : Apart a b c) :
    #(triple G a b c) ≤ 3 := by
  by_contra! h
  obtain ⟨x,u,v,w,t,p,q,r,xu,xv,xw,uv,uw,vw⟩ := three_lt_card_iff.mp h
  obtain ⟨ax,bx,cx⟩ := mem_triple.mp t
  obtain ⟨au,bu,cu⟩ := mem_triple.mp p
  obtain ⟨av,bv,cv⟩ := mem_triple.mp q
  obtain ⟨aw,bw,cw⟩ := mem_triple.mp r
  exact no (corner_copy ax.symm bx.symm cx.symm abc ⟨uv,uw,vw⟩ xu.symm xv.symm xw.symm
    (mem_joint.mpr ⟨au,bu⟩) (mem_joint.mpr ⟨av,cv⟩) (mem_joint.mpr ⟨bw,cw⟩)
    cu.ne.symm bv.ne.symm aw.ne.symm)

omit [Fintype V] in
lemma forced (s : 1 < #S) (t : 1 < #T) (w : V)
    (bad : ∀ i ∈ S, ∀ j ∈ T, ¬ Apart i j w) : S ⊆ T := by
  have pair (i : V) (hi : i ∈ S) (iw : i ≠ w) : T = {i,w} := by
    apply eq_of_subset_of_card_le
    · intro j hj
      rw [mem_insert,mem_singleton]
      have := bad i hi j hj
      unfold Apart at this
      grind
    exact (card_le_two).trans t
  intro i hi
  by_cases iw : i = w
  · obtain ⟨j,hj,ne⟩ := exists_mem_ne s w
    rw [pair j hj ne,iw]
    simp
  rw [pair i hi iw]
  simp

lemma witness_many (high : 3 ≤ #(joint G a b)) (x : V) :
    1 < #((joint G a b).erase x) := by
  have := pred_card_le_card_erase (s := joint G a b) (a := x)
  omega

theorem forced_neighbour (no : ¬corner ⊑ G)
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c) (abc : Apart a b c)
    (ab : ¬ G.Adj a b) (ac : ¬ G.Adj a c)
    (p : 3 ≤ #(joint G a b)) (q : 3 ≤ #(joint G a c))
    (r : 2 ≤ #(joint G b c)) : joint G a b ⊆ ns G c := by
  obtain ⟨w,hw,wx⟩ := second_centre x r
  have e := forced (witness_many p x) (witness_many q x) w
    (fun u hu v hv g => by
      obtain ⟨ux,ua⟩ := mem_erase.mp hu
      obtain ⟨vx,va⟩ := mem_erase.mp hv
      exact no (corner_copy xa xb xc abc g ux vx wx ua va hw
        (fun t => ac (t ▸ (mem_joint.mp ua).1))
        (fun t => ab (t ▸ (mem_joint.mp va).1))
        (fun t => ab (t ▸ (mem_joint.mp hw).1.symm))))
  intro z hz
  by_cases zx : z = x
  · exact mem_ns.mpr (zx.symm ▸ xc.symm)
  exact mem_ns.mpr (mem_joint.mp (mem_erase.mp (e (mem_erase.mpr ⟨zx,hz⟩))).2).2

#print axioms triple_bound
#print axioms forced
#print axioms forced_neighbour
end Bounds766.Seven
