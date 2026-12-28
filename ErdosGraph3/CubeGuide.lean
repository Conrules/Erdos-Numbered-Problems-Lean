import ErdosGraph3.CubeParityCut

/-!
# A tournament on the directions specifies the forbidden pairs

For each direction i take a set B i of outgoing directions.
At an even lower word the incoming directions cannot support
two retained i-edges on their square. At an odd lower word the
outgoing directions cannot do so. Exactly one direction of each
square is constrained when B is a tournament. The remaining
choices are arbitrary, with no permutation invariance required.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {B : Finset V} {i j : V} {x : Finset V}

def reflect (B : Finset V) (i : V) (x : Finset V) := flips B (x.erase i)

def gate (B : Finset V) (i j : V) (x : Finset V) :=
  ((x.erase i).card % 2 = 0 ↔ j ∉ reflect B i x)

def NoDouble (f : Rules V) (i : V) (B : Finset V) :=
  ∀ j, j ≠ i → ∀ x, gate B i j x → f i x = 1 → f i (toggle j x) = 1 → False

structure Tournament (V : Type*) where
  out : V → Finset V
  off : ∀ i, i ∉ out i
  opp : ∀ i j, i ≠ j → (j ∈ out i ↔ i ∉ out j)

theorem gate_base (ni : i ∉ x) (nj : j ∉ x) :
    gate B i j x ↔ (x.card % 2 = 0 ↔ j ∉ B) := by
  simp [gate,reflect,flips,erase_eq_of_notMem ni,nj]

theorem erase_toggle (ne : j ≠ i) (x : Finset V) :
    (toggle j x).erase i = toggle j (x.erase i) := by
  by_cases u : j ∈ x
  · simp [toggle,u,ne,erase_right_comm]
  · simp [toggle,u,erase_insert_of_ne ne]

theorem reflect_toggle (ne : j ≠ i) (B x : Finset V) :
    reflect B i (toggle j x) = toggle j (reflect B i x) := by
  ext a
  rw [reflect,erase_toggle ne,reflect]
  by_cases h : a = j
  · subst a
    simp [flips]
    tauto
  · simp [flips,toggle_other h]

theorem toggle_count (j : V) (x : Finset V) :
    (toggle j x).card % 2 = 0 ↔ x.card % 2 ≠ 0 := by
  by_cases h : j ∈ x
  · have p := card_pos.mpr (show x.Nonempty from ⟨_,h⟩)
    rw [toggle,if_pos h,card_erase_of_mem h]
    omega
  · rw [toggle,if_neg h,card_insert_of_notMem h]
    omega

theorem gate_toggle (ne : j ≠ i) (B x : Finset V) :
    gate B i j (toggle j x) ↔ gate B i j x := by
  rw [gate,gate,reflect_toggle ne,erase_toggle ne,toggle_count,mem_toggle_self]
  tauto

namespace Tournament

def Respects (T : Tournament V) (f : Rules V) := ∀ i, NoDouble f i (T.out i)

theorem Respects.free [Fintype V] {T : Tournament V} {f : Rules V}
    (h : T.Respects f) : SquareFree univ f := by
  intro i _ j _ lt x ni nj a b c d
  by_cases u : gate (T.out i) i j x
  · exact h i j lt.ne' x u a (by rwa [toggle,if_neg nj])
  · have v : gate (T.out j) j i x := by
      rw [gate_base nj ni]
      rw [gate_base ni nj,T.opp i j lt.ne] at u
      tauto
    exact h j i lt.ne x v c (by rwa [toggle,if_neg ni])

def ordered (V : Type*) [LinearOrder V] [Fintype V] : Tournament V where
  out := post univ
  off := by simp
  opp := by
    intro i j h
    simp only [mem_post,mem_univ,true_and,not_lt]
    exact ⟨le_of_lt,fun e => lt_of_le_of_ne e h⟩

end Tournament

#print axioms gate_toggle
#print axioms Tournament.Respects.free
end Bounds86
