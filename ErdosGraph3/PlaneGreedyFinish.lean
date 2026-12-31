import ErdosGraph3.PlaneGreedyAffordable
import Mathlib.Data.Finset.Max

/-!
# Eliminating the remaining misses

Minimize the number of missed blocks among affordable
extensions of the current set. Any miss would permit a
strict decrease without exceeding the cap.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable [Fintype L]

variable [Fintype P]

def valid (A : L → Finset P) (H : ℕ) (S : Finset P) := ∀ i, hits A S i ≤ H

theorem Terminal.finish (w : Terminal H f) (h : Family A n)
    (v : affordable A f n S) (s : valid A H S) :
    ∃ T : Finset P, S ⊆ T ∧ Meets A T H := by
  let B := univ.filter (fun T : Finset P => S ⊆ T ∧ affordable A f n T ∧ valid A H T)
  have j : S ∈ B := mem_filter.mpr ⟨mem_univ _,Subset.rfl,v,s⟩
  obtain ⟨T,l,u⟩ := exists_min_image B (fun T => (missed A T).card) ⟨_,j⟩
  obtain ⟨e,a,b⟩ := (mem_filter.mp l).2
  refine ⟨T,e,?_,fun i => Nat.cast_le.mpr (b i)⟩
  intro i
  by_contra! g
  have m : i ∈ missed A T := mem_filter.mpr ⟨mem_univ _,by omega⟩
  obtain ⟨p,y,z⟩ := w.pick h a m
  have x : insert p T ∈ B :=
    mem_filter.mpr ⟨mem_univ _,e.trans (subset_insert _ _),z,below b (mem_inter.mp y).2⟩
  have k : holes A T ≤ holes A (insert p T) := Nat.cast_le.mpr (u _ x)
  linarith only [k,cover_one m (mem_inter.mp y).1]
#print axioms Terminal.finish
end Bounds1159.Greedy
