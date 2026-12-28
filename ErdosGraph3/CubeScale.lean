import ErdosGraph3.CubeFalling
import ErdosGraph3.CubeMean

/-!
# Weighted supports and simultaneous averaging

A containment test on a fixed set of axes has exactly computable
multiplicity under deletion. Weighted sums of such tests inherit
the same property. The last lemma treats one family of larger
supports and one family of pairs at once.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V W : Type*} {k m : ℕ}

theorem support_scales {S : Finset V} (h : S.card = k+1) (c : ℝ) :
    Scales k (fun J => if S ⊆ J then c else 0) := by
  intro J
  by_cases u : S ⊆ J
  · have e (a : V) (_ : a ∈ J) :
        (if S ⊆ J.erase a then c else 0) = c - if a ∈ S then c else 0 := by
      by_cases t : a ∈ S
      · have p : ¬ S ⊆ J.erase a := fun l => notMem_erase _ _ (l t)
        rw [if_neg p,if_pos t,sub_self]
      · have p : S ⊆ J.erase a :=
          fun b hb => mem_erase.mpr ⟨by rintro rfl; contradiction,u hb⟩
        rw [if_pos p,if_neg t,sub_zero]
    have f : J.filter (· ∈ S) = S := by
      ext a
      exact mem_filter.trans ⟨And.right,fun b => ⟨u b,b⟩⟩
    simp only [if_pos u]
    rw [sum_congr rfl e,sum_sub_distrib,← sum_filter,f,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,h,Nat.cast_succ]
    ring
  · have p (a : V) : ¬ S ⊆ J.erase a := fun l => u (l.trans (erase_subset _ _))
    simp [p,u]

theorem scales_sum {s : Finset W} {w : W → Finset V → ℝ}
    (h : ∀ i ∈ s, Scales k (w i)) : Scales k (fun J => ∑ i ∈ s, w i J) := by
  intro J
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i hi => h i hi J

theorem scales_pairs {q : V → V → ℝ} (h : ∀ i, q i i = 0) :
    Scales 1 (pairs q) := by
  intro J
  rw [erase_pairs h,Nat.cast_one]
  ring

theorem two_statistics {I : Finset V} (b : V → ℝ) {u w : Finset V → ℝ}
    (hu : Scales k u) (hw : Scales 1 w) (t : k < m) (pm : 2 ≤ m)
    (z : m ≤ I.card) (s : ∀ J ⊆ I, J.card = m → (∑ i ∈ J, b i) ≤ u J + w J) :
    (∑ i ∈ I, b i) ≤ adjusted k m u I + adjusted 1 m w I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have q : (1 : ℝ) < I.card := by exact_mod_cast (show 1 < I.card by omega)
    by_cases c : I.card = m
    · rw [adjusted,adjusted,c,div_self (fall_nat_pos t).ne',
        div_self (fall_nat_pos (show 1 < m by omega)).ne',one_mul,one_mul]
      exact s I Subset.rfl c
    have h (a : V) (ha : a ∈ I) :
        (∑ i ∈ I.erase a, b i) ≤ adjusted k m u (I.erase a) + adjusted 1 m w (I.erase a) :=
      ih (I.erase a) (erase_ssubset ha) (by rw [card_erase_of_mem ha]; omega)
        (fun J e => s J (e.trans (erase_subset _ _)))
    have e := sum_le_sum h
    rw [erase_sum,sum_add_distrib,hu.adjust I (by omega),hw.adjust I (by omega),
      ← mul_add] at e
    exact (mul_le_mul_iff_right₀ (sub_pos.mpr q)).mp e

#print axioms support_scales
#print axioms two_statistics
end Bounds86
