import ErdosGraph3.CubeRigidLocal

/-!
# The threshold of one quarter missing at every word

Unless all edges are absent, a cube with only zero-, three-
and four-edge squares cannot have more than n/4 absent edges
at every word. At the boundary one present direction already
forces an exact partition into four blocks of the same size.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rigid

variable {n d : ℕ} {f g : Rules (Fin n)} {i j k : Fin n} {x : Finset (Fin n)}

structure PackedLaw (d : ℕ) (f : Rules (Fin n)) : Prop extends Law f where
  pos : 0 < d
  dim : n ≤ 4*d
  many : ∀ x, d ≤ (lost f x).card

theorem at_empty (h : Law f) (p : ∃ i x, f i x = 1) : (live f ∅).Nonempty := by
  by_contra z
  have a : lost f ∅ = univ := eq_univ_of_forall fun i =>
    inactive.mp (fun v => z ⟨i,v⟩)
  have w (x : Finset (Fin n)) : lost f x = univ := by
    induction x using Finset.induction_on with
    | empty => exact a
    | @insert i x ni ih =>
      rw [← show toggle i x = insert i x from if_neg ni]
      exact (h.frozen (show i ∈ lost f x by rw [ih]; exact mem_univ _)).trans ih
  obtain ⟨i,x,e⟩ := p
  exact (mem_lost.mp (show i ∈ lost f x by rw [w]; exact mem_univ _)) e

namespace PackedLaw
variable (h : PackedLaw d f)
include h

theorem arcs (x : Finset (Fin n)) : System (live f x) (out f x) d :=
  h.toLaw.local_system h.many x

theorem small (x : Finset (Fin n)) : (live f x).card ≤ 3*d := by
  have w := complement_card f x
  have e := h.many x
  have v := h.dim
  omega

theorem four (a : i ∈ live f x) : n = 4*d ∧ (lost f x).card = d := by
  have t := (h.arcs x).size_eq (h.small x) a h.pos
  have u := complement_card f x
  have v := h.dim
  have w := h.many x
  omega

theorem out_card (a : i ∈ live f x) : (out f x i).card = d :=
  ((h.arcs x).balanced (h.small x)).1 i a

theorem back_card (a : i ∈ live f x) : (back f x i).card = d :=
  ((h.arcs x).balanced (h.small x)).2 i a

theorem third_card (a : i ∈ live f x) : (third f x i).card = d := by
  obtain ⟨k,b⟩ := card_pos.mp (h.pos.trans_eq (h.out_card a).symm)
  have e : back f x k = third f x i := (h.arcs x).next (h.small x) a b
  rw [← e]
  exact h.back_card (h.toLaw.inside a b)

theorem follow (a : i ∈ live f x) (b : j ∈ out f x i) : out f x j = back f x i :=
  (h.arcs x).prior (h.small x) a b

theorem precede (_a : i ∈ live f x) (b : j ∈ back f x i) : out f x j = third f x i :=
  (h.arcs x).source (h.small x) (mem_in.mp b).1 (mem_in.mp b).2

theorem parallel (a : i ∈ live f x) (b : j ∈ third f x i) : out f x j = out f x i :=
  (h.arcs x).unrelated (h.small x) a b h.pos

end PackedLaw

end Rigid

#print axioms Rigid.at_empty
#print axioms Rigid.PackedLaw.four
#print axioms Rigid.PackedLaw.third_card
#print axioms Rigid.PackedLaw.parallel
end Bounds86
