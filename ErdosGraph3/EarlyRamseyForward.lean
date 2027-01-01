import ErdosGraph3.EarlyRamseyMass

/-!
# Many choices have a large forward section

A pair may carry several labels. We ask for just half of all
ordered pairs to carry at least one. The conclusion keeps a
positive fraction of choices, in addition to a positive fraction
of the reservoir for each choice.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

def Seen (Γ : Finset (SimpleGraph V)) (x y : V) := ∃ E ∈ Γ, E.Adj x y

def Rich (μ : Law V) (Γ : Finset (SimpleGraph V)) (r : ℝ) : Prop :=
  ∀ ν : Law V, Dom r ν μ → 1/2 ≤ pr (ν.prod ν) (fun e => Seen Γ e.1 e.2)

omit [Fintype V] in
lemma Seen.rev (e : Seen Γ x y) : Seen Γ y x := by
  obtain ⟨E,g,v⟩ := e
  exact ⟨E,g,v.symm⟩

omit [Fintype V] in
lemma Seen.ne (e : Seen Γ x y) : x ≠ y := by
  obtain ⟨E,_,v⟩ := e
  exact v.ne

variable [LinearOrder V]

def row (Γ : Finset (SimpleGraph V)) (x : V) :=
  univ.filter fun y => x < y ∧ Seen Γ x y

lemma forward (ν : Law V) (Γ : Finset (SimpleGraph V)) :
    pr (ν.prod ν) (fun e => Seen Γ e.1 e.2) =
      2 * ∑ x, ν x * mass ν (row Γ x) := by
  let f := fun x y => if x < y ∧ Seen Γ x y then ν x * ν y else 0
  have u : ∀ x, ν x * mass ν (row Γ x) = ∑ y, f x y := by
    intro x
    rw [mass,row,Finset.mul_sum,sum_filter]
  unfold pr avg
  rw [Fintype.sum_prod_type,two_mul]
  simp_rw [u]
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [Law.prod,mul_one,f]
  by_cases l : Seen Γ x y
  · rcases lt_or_gt_of_ne l.ne with i|i
    · simp [l,i,not_lt.mpr i.le]
    simp [l,l.rev,i,not_lt.mpr i.le,mul_comm]
  have m : ¬Seen Γ y x := fun g => l g.rev
  simp [l,m]

theorem candidates (w : Rich μ Γ r) (u : 0 < mass μ T) (j : exp (-r) ≤ mass μ T) :
    ∃ B ⊆ T, mass μ T/8 ≤ mass μ B ∧ ∀ x ∈ B, mass μ T/8 ≤ mass μ (row Γ x ∩ T) := by
  let ν := restrict μ T u
  let X := univ.filter (fun x => 1/8 ≤ mass ν (row Γ x))
  have z := w ν (restrict_dom u j)
  rw [forward] at z
  have h : ∑ x, ν x * mass ν (row Γ x) ≤ 1/8 + mass ν X := by
    have a : ∑ x, ν x * (1/8) = 1/8 := by rw [←Finset.sum_mul,ν.total,one_mul]
    rw [←a]
    unfold X
    rw [mass,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    · exact le_add_of_nonneg_of_le (mul_nonneg (ν.pos _) (by norm_num))
        (mul_le_of_le_one_right (ν.pos _) (mass_le _ _))
    rename_i i
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (not_le.mp i).le (ν.pos _)
  refine ⟨X ∩ T,inter_subset_right,?_,?_⟩
  · rw [←restrict_mass u X,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (show (8:ℝ)⁻¹ ≤ mass ν X by linarith only [h,z]) u.le
  intro x e
  have l := (mem_filter.mp (mem_inter.mp e).1).2
  rw [←restrict_mass u,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (show (8:ℝ)⁻¹ ≤ mass ν (row Γ x) by linarith only [l]) u.le

#print axioms forward
#print axioms candidates
end Bounds562.Early
