import ErdosGraph3.RainbowCutDeficit

/-!
# Accounting for a sequence of disjoint column sets

On rows S omit the columns T and credit the resulting
change of excess to the row. Splitting an arbitrary test
set of rows in two doubles the absolute error. It leaves
the coefficient of the number of rows unchanged.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A S D : Finset X} {B T C : Finset Y} {i : Fin n}
  {θ r μ ρ ε δ : ℝ}

variable {w : X → ℝ}

def adjust (R : X → Y → Prop) (θ : ℝ) (S : Finset X) (T : Finset Y) (w : X → ℝ)
    (x : X) := w x - if x ∈ S then fee R θ T x else 0

def Cap (R : X → Y → Prop) (θ ρ : ℝ) (n : ℕ) (ε : ℝ) (B : Finset Y) (w : X → ℝ) : Prop :=
  ∀ (D : Finset X) (C : Finset Y), B ⊆ C → #C ≤ n →
    excess R θ D C + (∑ x ∈ D, w x) ≤ ρ*n*#D + ε

lemma adjust_sum (R : X → Y → Prop) (θ : ℝ) (S D : Finset X) (T : Finset Y)
    (w : X → ℝ) :
    ∑ x ∈ D, adjust R θ S T w x = (∑ x ∈ D, w x) - excess R θ (D ∩ S) T := by
  have e : D.filter (fun x => x ∈ S) = D ∩ S := by ext; simp
  rw [← rows_sum]
  simp only [adjust,sum_sub_distrib,← sum_filter,e]

lemma Cap.extend (h : Cap R θ ρ n ε (B \ T) w) (p : T ⊆ B) (S : Finset X) :
    Cap R θ ρ n (2*ε) B (adjust R θ S T w) := by
  intro D C b c
  have a := h (D ∩ S) (C \ T) (sdiff_subset_sdiff b Subset.rfl)
    ((card_le_card sdiff_subset).trans c)
  have d := h (D \ S) C (sdiff_subset.trans b) c
  have e := split_cols (p.trans b) R θ (D ∩ S)
  have v := split_rows R θ D S C
  have u : (∑ x ∈ D ∩ S, w x) + ∑ x ∈ D \ S, w x = ∑ x ∈ D, w x :=
    sum_inter_add_sum_sdiff ..
  have l : (#(D ∩ S):ℝ) + #(D \ S) = #D := by
    simpa using sum_inter_add_sum_sdiff D S (fun _ => (1:ℝ))
  rw [adjust_sum]
  linarith only [a,d,e,v,u,congrArg (fun k => ρ*n*k) l]

lemma adjust_gain (h : S ⊆ A)
    (e : excess R θ S T + μ*(#A:ℝ)*#T ≤ 0) (w : X → ℝ) :
    (∑ x ∈ A, w x) + μ*(#A:ℝ)*#T ≤ ∑ x ∈ A, adjust R θ S T w x := by
  rw [adjust_sum,inter_eq_right.mpr h]
  linarith only [e]

#print axioms adjust_sum
#print axioms Cap.extend
#print axioms adjust_gain
end Bounds810.Cuts
