import ErdosGraph3.CubeSquares

/-!
# Number of available coordinate squares

Of the words at any fixed pair of axes, exactly a quarter have
both bits zero. Summing over unordered pairs gives the ambient
number of squares. The formula also holds in dimensions zero
and one, interpreted as an identity without division.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem half_face (i : V) (p : Finset V → Prop) (h : ∀ x, p (toggle i x) ↔ p x) :
    2 * (uniform V).E (fun x => ind (i ∉ x ∧ p x)) = (uniform V).E (fun x => ind (p x)) := by
  let r (x : Finset V) := ind (i ∉ x ∧ p x)
  have e (x : Finset V) : r x + r (toggle i x) = ind (p x) := by
    dsimp only [r]
    rw [h]
    by_cases u : i ∈ x <;> simp [toggle,u,ind]
  have a := (uniform V).congr e
  rw [(uniform V).add,mean_toggle,← two_mul] at a
  exact a

variable {n : ℕ} {i j : Fin n}

theorem cube_one (i : Fin n) (x : Finset (Fin n)) : edgeRule (cube n) i x = 1 :=
  edge_iff.mpr (cube_adj_iff.mpr ⟨i,rfl⟩)

theorem cube_rate (lt : i < j) : 4 * sqRate (edgeRule (cube n)) i j = 1 := by
  have t := half_face i (fun x => j ∉ x) (fun _ => not_congr (toggle_other lt.ne'))
  have s := half_face j (fun _ => True) (fun _ => Iff.rfl)
  have p : (uniform (Fin n)).E (fun _ => ind True) = 1 := by
    rw [(uniform _).const]
    simp [ind]
  simp only [and_true,p] at s
  simp only [sqRate,full,lt,true_and,cube_one,and_true]
  linarith only [s,t]

theorem cube_two_rates (i j : Fin n) :
    4 * sqRate (edgeRule (cube n)) i j + 4 * sqRate (edgeRule (cube n)) j i =
      1 - if i = j then (1 : ℝ) else 0 := by
  rcases lt_trichotomy i j with t|t|t
  · have e : sqRate (edgeRule (cube n)) j i = 0 := by
      simp [sqRate,full,t.not_gt,ind,(uniform _).const]
    simp [e,cube_rate t,t.ne]
  · subst j
    simp
  · have e : sqRate (edgeRule (cube n)) i j = 0 := by
      simp [sqRate,full,t.not_gt,ind,(uniform _).const]
    simp [e,cube_rate t,t.ne']

theorem all_rates (n : ℕ) :
    8 * pairs (sqRate (edgeRule (cube n))) univ = (n : ℝ) * (n - (1 : ℝ)) := by
  let q := sqRate (edgeRule (cube n))
  have e : (∑ i, ∑ j, (4*q i j + 4*q j i)) = (n : ℝ) * (n - (1 : ℝ)) := by
    simp only [q,cube_two_rates,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_fin,mul_one]
    simp
    ring
  rw [show (∑ i, ∑ j, (4*q i j + 4*q j i)) = 8 * pairs q univ by
    simp only [sum_add_distrib,← mul_sum,pairs]
    rw [sum_comm (f := fun i j => q j i)]
    ring] at e
  exact e

theorem all_squares (n : ℕ) :
    8 * (squareCount (cube n) : ℝ) = (2 : ℝ)^n * n * (n - (1 : ℝ)) := by
  rw [← square_identity,mul_left_comm,all_rates,← mul_assoc]

#print axioms cube_rate
#print axioms all_squares
end Bounds86
