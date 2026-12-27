import ErdosGraph3.LatinRectangle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-!
# Recovering a Latin square from approximate block counts

Each symbol has mass in [D-e,D] on each horizontal and vertical
line. Choose a largest entry in each cell. If the sum of deficits
from D is less than 2D-e, the choices form a Latin square.

Indeed, a repeated symbol costs D on its line. A missing symbol
then forces a loss of at least D-e outside the line. The second
step works even when some of the crossing lines also have repeats.
-/

namespace Bounds811.Latin
open Finset

abbrev Counts := I → I → I → ℕ

def Top (A : Counts) (L : I → I → I) :=
  ∀ i j a, A i j a ≤ A i j (L i j)

def gap (D : ℕ) (A : Counts) (L : I → I → I) (i j : I) := D - A i j (L i j)

def price (D : ℕ) (A : Counts) (L : I → I → I) := ∑ i, ∑ j, gap D A L i j

structure Margins (D e : ℕ) (A : Counts) : Prop where
  row : ∀ i a, (∑ j, A i j a) ≤ D ∧ D ≤ (∑ j, A i j a) + e
  col : ∀ j a, (∑ i, A i j a) ≤ D ∧ D ≤ (∑ i, A i j a) + e

variable {A : Counts} {L : I → I → I} {D e : ℕ}

theorem choose_top (A : Counts) : ∃ L, Top A L := by
  have h : ∀ i j, ∃ a, ∀ b, A i j b ≤ A i j a := by
    intro i j
    obtain ⟨a,_,p⟩ := exists_max_image univ (A i j) univ_nonempty
    exact ⟨a,fun b => p b (mem_univ _)⟩
  choose L hL using h
  exact ⟨L,hL⟩

theorem Top.minimal (h : Top A L) (D : ℕ) (K : I → I → I) :
    price D A L ≤ price D A K :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => Nat.sub_le_sub_left (h i j (K i j)) _

private theorem pair_le (w : I → ℕ) {j k : I} (ne : j ≠ k) :
    w j + w k ≤ ∑ i, w i := by
  have h : ∑ i ∈ ({j,k} : Finset I), w i ≤ ∑ i, w i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  simpa [ne] using h

private theorem repeated {a : I → I → ℕ} {s : I → I}
    (cap : ∀ b, (∑ j, a j b) ≤ D) (bad : ¬Function.Injective s) :
    D ≤ ∑ j, (D - a j (s j)) := by
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨j,k,eq,ne⟩ := bad
  have le := (pair_le (fun x => a x (s j)) ne).trans (cap (s j))
  apply le_trans _ (pair_le (fun x => D - a x (s x)) ne)
  rw [eq] at le ⊢
  omega

private theorem off_row (m : Margins D e A) (h : Top A L) {i j a : I}
    (miss : L i j ≠ a) :
    A i j a ≤ ∑ z ∈ univ.erase i, gap D A L z j := by
  by_cases good : Function.Injective (fun k => L k j)
  · obtain ⟨z,hz⟩ := (Finite.injective_iff_surjective.mp good) a
    change L z j = a at hz
    have ne : z ≠ i := fun e => miss (e ▸ hz)
    have le := (pair_le (fun x => A x j a) ne.symm).trans (m.col j a).1
    apply le_trans _ (single_le_sum (f := fun z => gap D A L z j)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ _⟩))
    rw [gap,hz]
    omega
  · have low : D ≤ ∑ z, gap D A L z j :=
      repeated (a := fun z b => A z j b) (fun b => (m.col j b).1) good
    rw [← sum_erase_add _ _ (mem_univ i)] at low
    have le := h i j a
    have cap := (single_le_sum (f := fun z => A z j a) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (m.col j a).1
    unfold gap at low ⊢
    omega

theorem rows_of_low (m : Margins D e A) (h : Top A L)
    (low : price D A L + e < 2*D) (i : I) : Function.Injective (L i) := by
  by_contra bad
  have high : D ≤ ∑ j, gap D A L i j :=
    repeated (a := A i) (fun b => (m.row i b).1) bad
  rw [Finite.injective_iff_surjective] at bad
  unfold Function.Surjective at bad
  push Not at bad
  obtain ⟨a,miss⟩ := bad
  have other := sum_le_sum (s := univ) (fun j _ => off_row m h (miss j))
  rw [sum_comm] at other
  have w := (m.row i a).2
  unfold price at low
  rw [← sum_erase_add _ _ (mem_univ i)] at low
  omega

theorem square_of_low (m : Margins D e A) (h : Top A L)
    (low : price D A L + e < 2*D) : Square L := by
  refine ⟨rows_of_low m h low,?_⟩
  let B : Counts := fun i j => A j i
  let T := fun i j => L j i
  have n : Margins D e B := ⟨m.col,m.row⟩
  have ht : Top B T := fun i j => h j i
  have eq : price D B T = price D A L := by
    unfold price
    rw [sum_comm]; rfl
  apply rows_of_low n ht
  rwa [eq]

#print axioms square_of_low
end Bounds811.Latin
