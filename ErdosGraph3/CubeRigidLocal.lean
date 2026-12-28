import ErdosGraph3.CubeRigidTriple

/-!
# The orientation on the present directions of a word

If every square has zero, three or four edges, moving along
a missing direction preserves the entire set of missing
directions. Moving along a present one gives a disjoint set.
For present i, draw an arc from i to each direction missing
after flipping bit i. These arcs satisfy the local hypotheses.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rigid

variable {n d : ℕ} {f g : Rules (Fin n)} {i j k : Fin n} {x : Finset (Fin n)}

def lost (f : Rules (Fin n)) (x : Finset (Fin n)) :=
  univ.filter fun i => f i x ≠ 1

def live (f : Rules (Fin n)) (x : Finset (Fin n)) :=
  univ.filter fun i => f i x = 1

def out (f : Rules (Fin n)) (x : Finset (Fin n)) (i : Fin n) :=
  lost f (toggle i x)

def back (f : Rules (Fin n)) (x : Finset (Fin n)) (i : Fin n) :=
  incoming (live f x) (out f x) i

def third (f : Rules (Fin n)) (x : Finset (Fin n)) (i : Fin n) :=
  rest (live f x) (out f x i) (back f x i)

@[simp] theorem mem_lost : i ∈ lost f x ↔ f i x ≠ 1 := by simp [lost]

@[simp] theorem mem_live : i ∈ live f x ↔ f i x = 1 := by simp [live]

theorem inactive : i ∉ live f x ↔ i ∈ lost f x := by simp

theorem complement_card (f : Rules (Fin n)) (x : Finset (Fin n)) :
    (live f x).card + (lost f x).card = n := by
  simpa only [live,lost,card_univ,Fintype.card_fin] using
    card_filter_add_card_filter_not (s := univ) (fun i => f i x = 1)

structure Law (f : Rules (Fin n)) : Prop where
  blind : Blind univ f
  rule : Dense.MissingRule f

namespace Law
variable (h : Law f)
include h

theorem frozen (a : i ∈ lost f x) : out f x i = lost f x := by
  ext j
  rw [out,mem_lost,mem_lost]
  have g := mem_lost.mp a
  constructor
  · intro e
    have t := (h.rule j i (toggle i x) e).mpr
    rw [toggle_twice,h.blind.toggle (mem_univ i)] at t
    exact t g
  intro u
  exact (h.rule j i x u).mpr g

theorem apart (a : i ∈ live f x) : Disjoint (lost f x) (out f x i) := by
  refine disjoint_left.mpr ?_
  intro j u v
  exact (h.rule j i x (mem_lost.mp u)).mp (mem_lost.mp v) (mem_live.mp a)

theorem next_live (a : i ∈ live f x) : i ∈ live f (toggle i x) := by
  rw [mem_live,h.blind.toggle (mem_univ i)]
  exact mem_live.mp a

theorem inside (a : i ∈ live f x) : out f x i ⊆ live f x := by
  intro j b
  exact by_contra fun e => disjoint_left.mp (h.apart a) (inactive.mp e) b

theorem arrow (a : i ∈ live f x) (t : j ∈ out f x i) : i ∉ out f x j := by
  intro e
  have z : out f (toggle j x) i = out f x j := h.frozen e
  have w : out f (toggle j x) i = out f x i := by
    rw [out,toggle_comm]
    exact h.frozen t
  rw [← z,w] at e
  exact (mem_lost.mp e) (mem_live.mp (h.next_live a))

theorem apart_after (a : i ∈ live f x) (t : j ∈ out f x i) :
    Disjoint (out f x i) (out f x j) := by
  have u : i ∈ live f (toggle j x) := by_contra fun e => h.arrow a t (inactive.mp e)
  have z : out f (toggle j x) i = out f x i := by
    rw [out,toggle_comm]
    exact h.frozen t
  rw [← z]
  exact (h.apart u).symm

theorem local_system (l : ∀ x, d ≤ (lost f x).card) (x : Finset (Fin n)) :
    System (live f x) (out f x) d where
  inside _ a := h.inside a
  size i _ := l (toggle i x)
  noReverse _ a _ t := h.arrow a t
  separate _ a _ t := h.apart_after a t

theorem mem_back (a : i ∈ live f x) : j ∈ back f x i ↔ i ∈ out f x j := by
  rw [back,mem_in]
  refine ⟨And.right,fun t => ⟨?_,t⟩⟩
  by_contra u
  rw [h.frozen (inactive.mp u)] at t
  exact mem_lost.mp t (mem_live.mp a)

theorem back_same (a : i ∈ live f x) : back f (toggle i x) i = back f x i := by
  ext j
  rw [h.mem_back (h.next_live a),h.mem_back a,out,out,mem_lost,mem_lost,
    toggle_comm j i,h.blind.toggle (mem_univ i)]

end Law

end Rigid

#print axioms Rigid.Law.frozen
#print axioms Rigid.Law.apart
#print axioms Rigid.Law.local_system
end Bounds86
