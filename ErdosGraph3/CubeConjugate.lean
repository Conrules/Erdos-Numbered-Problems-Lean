import ErdosGraph3.CubeProduct
import ErdosGraph3.CubeFlips

/-!
# Partitioning the directions by their effective letters

For a fixed word, color direction i by the group element obtained
by conjugating its letter by the prefix ending before i. Switching
on an i-bit of color a conjugates every later color by a. Exactly
the old a-class is fixed as a set. This holds equally for erasures.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {I : Finset V} {J : Finset V → Finset V}

theorem closed_of_toggle (p : ∀ x i, i ∈ J x → J (toggle i x) = J x) : Closed J := by
  intro x y
  obtain ⟨w,hw,e⟩ := flips_paste (J x) x y
  rw [← e]
  clear e
  replace hw := mem_powerset.mp hw
  induction w using Finset.induction_on with
  | empty => simp [flips]
  | @insert i w hi ih =>
    have t := ih ((subset_insert _ _).trans hw)
    have b : flips (insert i w) x = toggle i (flips w x) := by
      ext k
      by_cases r : k = i
      · subst k
        by_cases a : i ∈ x <;> simp [flips,toggle,hi,a]
      · rw [toggle_other r]
        simp [flips,r]
    rw [b,p,t]
    rw [t]
    exact hw (mem_insert_self _ _)

variable {G : Type*} [Group G] {g : V → G} {x : Finset V} {a : G} {i : V}

theorem effective_late (g : V → G) {j : V} (t : j ≤ i) :
    effective g (insert i x) j = effective g x j := by
  rw [effective,pre_late t]
  rfl

theorem effective_class (n : i ∉ x) (h : effective g x i = a) :
    part I (effective g) a (insert i x) = part I (effective g) a x := by
  ext j
  simp only [part,mem_filter]
  rcases le_or_gt j i with t|t
  · rw [effective_late g t]
  rw [effective_insert g t n,h]
  constructor
  · rintro ⟨hj,e⟩
    exact ⟨hj,mul_left_cancel (a := a) (mul_inv_eq_iff_eq_mul.mp e)⟩
  · rintro ⟨hj,e⟩
    exact ⟨hj,by rw [e,mul_inv_cancel_right]⟩

theorem effective_partition (I : Finset V) (g : V → G) : Partition I (effective g) := by
  intro a
  apply closed_of_toggle
  intro x i hi
  have h := (mem_filter.mp hi).2
  by_cases z : i ∈ x
  · rw [toggle,if_pos z]
    have b : effective g (x.erase i) i = a := by
      rw [← effective_late g (le_refl i),insert_erase z]
      exact h
    simpa only [insert_erase z] using
      (effective_class (I := I) (notMem_erase i x) b).symm
  rw [toggle,if_neg z]
  exact effective_class z h

theorem in_color (h : i ∈ part I (effective g) a x) (y : Finset V) :
    effective g (paste (part I (effective g) a x) y x) i = a := by
  have z := (effective_partition I g a) x y
  exact (mem_filter.mp (z.symm ▸ h : i ∈ part I (effective g) a
    (paste (part I (effective g) a x) y x))).2

end Stream

#print axioms Stream.closed_of_toggle
#print axioms Stream.effective_partition
end Bounds86
