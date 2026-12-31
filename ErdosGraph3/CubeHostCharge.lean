import ErdosGraph3.CubeHostException

/-!
# Charging a heavy block

A block with eight or nine edges exceeds the target
of seven by at most two. We charge this excess to the endpoints.
When both ends have outside extensions, the extensions
must coincide and the cost can be split between both ends.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

omit [Fintype U] in
lemma Heavy.meet (h : Heavy G f i j) (no : ¬Q3 ⊑ G)
    (e : outside G f i j x) (u : outside G f j i y) : x = y := by
  by_contra t
  exact no (complete_block (exclude h.1) h.2.1 h.2.2.1 h.2.2.2 u.2 e.2
    (fun w => u.1 (mem_part.mp w)) (fun w => e.1 (mem_part.mp w)) (Ne.symm t))

def budget (G : SimpleGraph V) (f : V → U) (i : U) : ℕ :=
  3 - #(witnesses G f i)

def bonus (G : SimpleGraph V) (f : V → U) (i j : U) : ℕ :=
  if Heavy G f i j ∧ Single G f i j then budget G f i else 0

lemma Heavy.full (h : Heavy G f i j) (t : ¬∃ v, outside G f i j v) :
    2 ≤ bonus G f i j := by
  have e : Single G f i j := fun x _ u _ => (t ⟨x,u⟩).elim
  rw [bonus,if_pos ⟨h,e⟩,budget]
  have z : #(witnesses G f i) < 2 := lt_of_not_ge fun k => t (other_witness k j)
  omega

lemma Heavy.share (h : Heavy G f i j) (no : ¬Q3 ⊑ G) (u : outside G f j i y) :
    1 ≤ bonus G f i j := by
  have e : Single G f i j := fun _ _ a b => (h.meet no a u).trans (h.meet no b u).symm
  rw [bonus,if_pos ⟨h,e⟩,budget]
  have z := e.small
  omega

lemma Heavy.cover (h : Heavy G f i j) (no : ¬Q3 ⊑ G) :
    2 ≤ bonus G f i j + bonus G f j i := by
  by_cases e : ∃ x, outside G f i j x
  · by_cases u : ∃ y, outside G f j i y
    · have g := h.share no u.choose_spec
      have l := h.swap.share no e.choose_spec
      omega
    exact (h.swap.full u).trans (Nat.le_add_left ..)
  exact (h.full e).trans (Nat.le_add_right ..)

#print axioms Heavy.meet
#print axioms Heavy.full
#print axioms Heavy.share
#print axioms Heavy.cover
end Bounds576.Host
