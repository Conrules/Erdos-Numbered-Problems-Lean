import ErdosGraph3.CubeMinusEdgeCollision

/-!
# Only quadratically many exceptional triples

For each ordered pair of vertices x,z, a block has at
most five choices for each of a,b and then at most three
choices of y. This makes it inexpensive to remove all the
vertices z in such blocks from the links.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

def Exceptional (G : SimpleGraph V) (x y z : V) : Prop :=
  ∃ a b u v, Block G x y z a b u v

def bad (G : SimpleGraph V) (x y : V) : Finset V :=
  univ.filter (Exceptional G x y)

@[simp] lemma mem_bad : z ∈ bad G x y ↔ Exceptional G x y z := by simp [bad]

lemma low (no : ¬cutCube ⊑ G) (h : z ∈ bad G x y) : #(joint G x z) ≤ 5 := by
  obtain ⟨a,b,u,v,p⟩ := mem_bad.mp h
  exact p.five no

def ends (G : SimpleGraph V) (x z a b : V) : Finset V :=
  univ.filter fun y => ∃ u v, Block G x y z a b u v

lemma ends_bound (no : ¬cutCube ⊑ G) (x z a b : V) : #(ends G x z a b) ≤ 3 := by
  rcases (ends G x z a b).eq_empty_or_nonempty with e|⟨y,h⟩
  · simp [e]
  obtain ⟨u,v,p⟩ := (mem_filter.mp h).2
  refine (card_le_card (t := {y,u,v}) ?_).trans card_le_three
  intro j hj
  obtain ⟨r,s,q⟩ := (mem_filter.mp hj).2
  exact Classical.byContradiction fun out => no (p.conflict q out)

theorem multiplicity (no : ¬cutCube ⊑ G) (x z : V) :
    #(univ.filter fun y => Exceptional G x y z) ≤ 75 := by
  by_cases r : #(joint G x z) ≤ 5
  · let W := joint G x z
    let f (p : V × V) := ends G x z p.1 p.2
    have sub : (univ.filter fun y => Exceptional G x y z) ⊆ (W ×ˢ W).biUnion f := by
      intro y hy
      obtain ⟨a,b,u,v,h⟩ := (mem_filter.mp hy).2
      exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨mem_joint.mpr ⟨h.xa,h.az.symm⟩,
        mem_joint.mpr ⟨h.xb,h.bz.symm⟩⟩,mem_filter.mpr ⟨mem_univ _,u,v,h⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    have v := sum_le_sum (s := W ×ˢ W) fun p _ => ends_bound no x z p.1 p.2
    rw [sum_const,smul_eq_mul,card_product] at v
    exact v.trans (Nat.mul_le_mul_right 3 (Nat.mul_le_mul r r))
  have e : ∀ y, ¬Exceptional G x y z := fun _ h => r (low no (mem_bad.mpr h))
  simp [e]

lemma row_bad (no : ¬cutCube ⊑ G) (x : V) :
    ∑ y, #(bad G x y) ≤ 75*Fintype.card V := by
  simp only [bad,card_filter]
  rw [sum_comm]
  have t := sum_le_sum (s := univ) fun z _ => multiplicity no x z
  simp only [card_filter,sum_const,smul_eq_mul,card_univ] at t
  rwa [mul_comm 75]

theorem bad_sum (no : ¬cutCube ⊑ G) :
    ∑ x, ∑ y, #(bad G x y) ≤ 75*(Fintype.card V)^2 := by
  have t := sum_le_sum (s := univ) fun x _ => row_bad no x
  rw [sum_const,smul_eq_mul,card_univ] at t
  exact t.trans_eq (by ring)

#print axioms low
#print axioms multiplicity
#print axioms bad_sum
end Bounds766.EdgeCube
