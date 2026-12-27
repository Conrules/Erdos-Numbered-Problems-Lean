import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max

/-!
# An explicit finite Ramsey threshold for uniform hypergraphs

The bound is uniform in the ambient ordered type. For each first
element, apply the lower-uniformity result to its link and retain a
large enough tail for the next step. Pigeonholing the colors of
the first elements finishes the proof.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

/-- Repeatedly reserve a first element, then thin the tail. -/
def reserve (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => r (reserve r t) + 1

/-- A coarse finite Ramsey number. The parameters are the number of
colors, the uniformity, and the requested size. -/
def cost (c : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | k+1 => fun m => reserve (cost c k) (c*m + 1)

variable {V : Type*} [LinearOrder V] {C : Type*} [Fintype C]

def MonoOn (k : ℕ) (c : Finset V → C) (S : Finset V) (z : C) :=
  ∀ T ⊆ S, T.card = k → c T = z

def FirstColor (k : ℕ) (c : Finset V → C) (S : Finset V) (g : V → C) :=
  ∀ i ∈ S, ∀ T ⊆ S, T.card = k → (∀ a ∈ T, i < a) → c (insert i T) = g i

omit [Fintype C] in
theorem by_first (r : ℕ → ℕ) {k : ℕ}
    (ih : ∀ (m : ℕ) (J : Finset V) (_ : r m ≤ J.card) (c : Finset V → C),
      ∃ S ⊆ J, m ≤ S.card ∧ ∃ z, MonoOn k c S z)
    (t : ℕ) (J : Finset V) (h : reserve r t ≤ J.card) (c : Finset V → C) :
    ∃ S ⊆ J, t ≤ S.card ∧ ∃ g, FirstColor k c S g := by
  induction t generalizing J with
  | zero => exact ⟨∅,empty_subset _,Nat.zero_le _,fun _ => c ∅,fun _ a => (notMem_empty _ a).elim⟩
  | succ t recu =>
    rw [reserve] at h
    have ne := card_pos.mp (show 0 < J.card by omega)
    let i := J.min' ne
    have hi : i ∈ J := min'_mem _ _
    have d := card_erase_of_mem hi
    obtain ⟨L,l,b,z,w⟩ := ih (reserve r t) (J.erase i) (by omega) (fun T => c (insert i T))
    obtain ⟨S,s,a,g,u⟩ := recu L b
    have sj := s.trans l
    have ni : i ∉ S := fun e => notMem_erase _ _ (sj e)
    refine ⟨insert i S,insert_subset hi (sj.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem ni]; omega,fun j => if j = i then z else g j,?_⟩
    intro j hj T hT hk hjT
    have sub : T ⊆ S := by
      intro x hx
      rcases mem_insert.mp (hT hx) with e|e
      · subst x
        exact ((min'_le J j (insert_subset hi (sj.trans (erase_subset _ _)) hj)).not_gt
          (hjT i hx)).elim
      · exact e
    by_cases e : j = i
    · subst j
      simp only [if_true]
      exact w T (sub.trans s) hk
    · simp only [if_neg e]
      exact u j ((mem_insert.mp hj).resolve_left e) T sub hk hjT

theorem finite_ramsey (k m : ℕ) (J : Finset V)
    (h : cost (Fintype.card C) k m ≤ J.card) (c : Finset V → C) :
    ∃ S ⊆ J, m ≤ S.card ∧ ∃ z, MonoOn k c S z := by
  induction k generalizing m J c with
  | zero =>
    refine ⟨J,Subset.rfl,h,c ∅,?_⟩
    intro T _ ht
    rw [card_eq_zero.mp ht]
  | succ k ih =>
    rw [cost] at h
    obtain ⟨A,a,b,g,t⟩ := by_first _ ih _ J h c
    obtain ⟨z,_,p⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := A) (t := univ) (f := g) (n := m) (fun _ _ => mem_univ _)
      (by rw [card_univ]; omega)
    refine ⟨_,(filter_subset _ _).trans a,p.le,z,?_⟩
    intro T hT ht
    have ne := card_pos.mp (show 0 < T.card by omega)
    let i := T.min' ne
    have hi : i ∈ T := min'_mem _ _
    have q := mem_filter.mp (hT hi)
    have y : T.erase i ⊆ A := (erase_subset _ _).trans (hT.trans (filter_subset _ _))
    have eq := t i q.1 (T.erase i) y (by rw [card_erase_of_mem hi,ht]; omega)
      (fun j hj => lt_of_le_of_ne (min'_le T _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm)
    rw [insert_erase hi] at eq
    exact eq.trans q.2

#print axioms finite_ramsey
end Bounds86
