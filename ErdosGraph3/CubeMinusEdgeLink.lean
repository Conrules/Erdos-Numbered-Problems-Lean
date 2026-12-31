import ErdosGraph3.CubeMinusEdgeSparse

/-!
# A nearly sharp local inequality for walks of length three

The link has one incidence per walk x,a,b,y. We discard
the opposite centres, the common neighbourhood and the
exceptional vertices in both orders. Each exceptional vertex
costs at most five incidences.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

def link (G : SimpleGraph V) (x y : V) : ℕ := arcs G (ns G x) (ns G y)

def triangle (G : SimpleGraph V) (x y : V) : ℕ :=
  arcs G (joint G x y) (ns G x)

def loss (G : SimpleGraph V) (x y : V) : ℕ :=
  (if G.Adj x y then D G x else 0) + triangle G x y + 5*#(bad G x y)

def removed (G : SimpleGraph V) (x y : V) : Finset V :=
  ({x} ∩ ns G y) ∪ joint G x y ∪ bad G x y

def keep (G : SimpleGraph V) (x y : V) : Finset V :=
  ns G x \ removed G y x

lemma keep_sub (G : SimpleGraph V) (x y : V) : keep G x y ⊆ ns G x :=
  sdiff_subset

lemma keep_arms (G : SimpleGraph V) (xy : x ≠ y) :
    Arms G x y (keep G x y) (keep G y x) := by
  have l {a b z : V} (p : z ∈ keep G a b) :
      G.Adj a z ∧ b ≠ z ∧ ¬G.Adj b z ∧ z ∉ bad G b a := by
    simp only [keep,removed,mem_sdiff,mem_union,mem_inter,mem_singleton,
      mem_joint,mem_ns,not_or] at p
    grind
  exact ⟨xy,fun _ e => (l e).1,fun _ e => (l e).1,fun e => (l e).2.1 rfl,
    fun e => (l e).2.1 rfl,disjoint_left.mpr fun _ p q => (l p).2.2.1 (l q).1,
    fun _ e => (l e).2.2.2,fun _ e => (l e).2.2.2⟩

lemma centre_charge (G : SimpleGraph V) (x y : V) :
    arcs G ({x} ∩ ns G y) (ns G x) ≤ if G.Adj x y then D G x else 0 := by
  by_cases p : G.Adj x y
  · rw [if_pos p]
    have s := arcs_mono G (show {x} ∩ ns G y ⊆ ({x} : Finset V) from inter_subset_left)
      (Subset.refl (ns G x))
    refine s.trans ?_
    rw [arcs,sum_singleton]
    exact into_degree G _ _
  have e : {x} ∩ ns G y = ∅ := by ext z; simp [G.adj_comm y x,p]
  simp [e,arcs]

lemma removal (no : ¬cutCube ⊑ G) (x y : V) :
    arcs G (removed G x y) (ns G x) ≤ loss G x y := by
  have t : arcs G (bad G x y) (ns G x) ≤ #(bad G x y)*5 := by
    apply arcs_bound
    intro z hz
    rw [show into G z (ns G x) = joint G z x from rfl,joint_comm]
    exact low no hz
  unfold removed loss triangle
  refine (arcs_cover G _ (Subset.refl _)).trans (Nat.add_le_add ?_ (t.trans_eq (mul_comm ..)))
  exact (arcs_cover G _ (Subset.refl _)).trans (Nat.add_le_add (centre_charge G x y) le_rfl)

lemma split (G : SimpleGraph V) (x y : V) :
    ns G x ⊆ keep G x y ∪ removed G y x := by
  intro z hz
  by_cases w : z ∈ removed G y x
  · exact mem_union_right _ w
  exact mem_union_left _ (mem_sdiff.mpr ⟨hz,w⟩)

theorem link_bound (no : ¬cutCube ⊑ G) (xy : x ≠ y) :
    link G x y ≤ D G x + D G y + loss G x y + loss G y x := by
  have h := arcs_cover G (ns G y) (split G x y)
  have g := arcs_cover G (keep G x y) (split G y x)
  rw [arcs_flip G (ns G y),arcs_flip G (keep G y x)] at g
  have m := (arcs_mono G (Subset.refl (removed G x y)) (keep_sub G x y)).trans
    (removal no x y)
  have p := (keep_arms G xy).sparse no
  have u := card_le_card (keep_sub G x y)
  have v := card_le_card (keep_sub G y x)
  have w := removal no y x
  unfold link D
  omega

#print axioms keep_arms
#print axioms removal
#print axioms link_bound
end Bounds766.EdgeCube
