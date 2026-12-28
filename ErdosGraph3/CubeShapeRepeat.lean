import ErdosGraph3.CubeShapeProject

/-!
# Replicating each direction the same number of times

A plan consists of m classes of d active directions in the
larger n-cube. Any surplus coordinates can be assigned
arbitrary labels. Their edge rule will be chosen separately.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

structure Plan (m n d : ℕ) where
  used : Finset (Fin n)
  lab : Fin n → Fin m
  onto : Function.Surjective lab
  size : used.card = m*d
  totals : ∀ g : Fin m → ℝ, ∑ i ∈ used, g (lab i) = d * ∑ j, g j

def plan (hm : 0 < m) (hd : 0 < d) (h : m*d ≤ n) : Plan m n d := by
  let S := active n (m*d)
  have e : S.card = m*d := active_card h
  let u : ↥S ≃ Fin m × Fin d :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,e,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin])
  let a := fun i : Fin n => if hi : i ∈ S then (u ⟨i,hi⟩).1 else (⟨0,hm⟩ : Fin m)
  refine ⟨S,a,?_,e,?_⟩
  · intro j
    obtain ⟨⟨i,hi⟩,r⟩ := u.surjective (j,⟨0,hd⟩)
    exact ⟨i,by simp [a,hi,r]⟩
  intro g
  calc
    ∑ i ∈ S, g (a i) = ∑ i : ↥S, g (u i).1 := by
      rw [← sum_attach S (fun i => g (a i))]
      exact sum_congr rfl fun i _ => by simp [a,i.property]
    _ = ∑ j : Fin m × Fin d, g j.1 := Equiv.sum_comp u (fun j => g j.1)
    _ = d * ∑ j, g j := by
      simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]

namespace Plan

variable (D : Plan m n d)

theorem totals₂ (g : Fin m → Fin m → ℝ) :
    pairs (fun i j => g (D.lab i) (D.lab j)) D.used = (d:ℝ)^2 * pairs g univ := by
  unfold pairs
  have b (i : Fin n) := D.totals (g (D.lab i))
  simp only [b,← mul_sum]
  rw [D.totals (fun i => ∑ j, g i j)]
  ring

def spare := (univ : Finset (Fin n)) \ D.used

theorem spare_size : D.spare.card = n - m*d := by
  rw [spare,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,D.size]

theorem add_sizes : m*d + D.spare.card = n := by
  have t : D.used.card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
  rw [D.size,card_univ,Fintype.card_fin] at t
  rw [D.spare_size]
  omega

theorem split_sum (g : Fin n → ℝ) :
    ∑ i, g i = (∑ i ∈ D.used, g i) + ∑ i ∈ D.spare, g i := by
  rw [spare,add_comm,sum_sdiff (subset_univ _)]

end Plan

end Shape

#print axioms Shape.plan
#print axioms Shape.Plan.totals₂
#print axioms Shape.Plan.add_sizes
#print axioms Shape.Plan.split_sum
end Bounds86
