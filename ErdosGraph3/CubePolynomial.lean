import ErdosGraph3.CubeBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Coordinate rules in algebraic normal form

For an edge in direction i, only bits other than i can occur.
A monomial indexed by a set S takes value one exactly when all
bits in S are present. Thus evaluation over the field of order two
is a sum over subsets of the input.

We allow higher layers to be nonzero as long as they are symmetric
on the two sides of the direction. This relaxation is essential
when passing to coordinate faces.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {a : Rules V}

def bits (I : Finset V) (i : V) (x : Finset V) := (x ∩ I).erase i

def eval (I : Finset V) (a : Rules V) : Rules V :=
  fun i x => ∑ s ∈ (bits I i x).powerset, a i s

/-- Swapping one index does not change a coefficient of order strictly
larger than d, provided the two indices are on the same side of i. -/
def Level (d : ℕ) (I : Finset V) (a : Rules V) :=
  ∀ i ∈ I, ∀ u ∈ I, ∀ v ∈ I, SameSide i u v →
    ∀ s ⊆ I, i ∉ s → u ∉ s → v ∉ s → d ≤ s.card →
      a i (insert u s) = a i (insert v s)

def LowDegree (d : ℕ) (I : Finset V) (a : Rules V) :=
  ∀ i ∈ I, ∀ s ⊆ I, i ∉ s → d < s.card → a i s = 0

theorem SameSide.ne {i u v : V} (h : SameSide i u v) : u ≠ i ∧ v ≠ i := by
  rcases h with ⟨t,s⟩|⟨t,s⟩
  · exact ⟨t.ne,s.ne⟩
  · exact ⟨t.ne',s.ne'⟩

theorem LowDegree.level {d : ℕ} (h : LowDegree d I a) : Level d I a := by
  intro i hi u hu v hv g s hs ni nu nv t
  have eu := h i hi _ (insert_subset hu hs) (by simp [g.ne.1.symm,ni])
    (by rw [card_insert_of_notMem nu]; omega)
  have ev := h i hi _ (insert_subset hv hs) (by simp [g.ne.2.symm,ni])
    (by rw [card_insert_of_notMem nv]; omega)
  exact eu.trans ev.symm

@[simp] theorem mem_bits {i j : V} {x : Finset V} :
    j ∈ bits I i x ↔ j ≠ i ∧ j ∈ x ∧ j ∈ I := by simp [bits]

theorem eval_blind (I : Finset V) (a : Rules V) : Blind I (eval I a) := by
  intro i _ x
  have e : bits I i (insert i x) = bits I i x := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  simp only [eval,e]

theorem bits_add {u i : V} (h : u ∈ I) (e : u ≠ i) (x : Finset V) :
    bits I i (insert u x) = insert u (bits I i x) := by
  ext j
  by_cases g : j = u
  · subst j
    simp [h,e]
  · simp [g]

theorem eval_add {u i : V} (h : u ∈ I) (e : u ≠ i) {x : Finset V} (m : u ∉ x) :
    eval I a i (insert u x) = eval I a i x +
      ∑ s ∈ (bits I i x).powerset, a i (insert u s) := by
  unfold eval
  rw [bits_add h e,sum_powerset_insert (show u ∉ bits I i x by simp [m])]

theorem Level.zero (h : Level 0 I a) : SideSymmetric I (eval I a) := by
  intro i hi u hu v hv g x nu nv
  rw [eval_add hu g.ne.1 nu,eval_add hv g.ne.2 nv]
  apply congrArg (_ + ·)
  refine sum_congr rfl ?_
  intro s hs
  have e := mem_powerset.mp hs
  exact h i hi u hu v hv g s (fun j hj => (mem_bits.mp (e hj)).2.2)
    (fun z => (mem_bits.mp (e z)).1 rfl)
    (fun z => nu (mem_bits.mp (e z)).2.1)
    (fun z => nv (mem_bits.mp (e z)).2.1) (Nat.zero_le _)

#print axioms LowDegree.level
#print axioms eval_blind
#print axioms Level.zero
end Bounds86
