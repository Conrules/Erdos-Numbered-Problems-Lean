import ErdosGraph3.SchutteLevels
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# Comparing uniform samples with independent samples

Finite sums suffice. The likelihood ratio is evaluated only on the
subsets that occur in a given branch. No independence after conditioning
on a branch is required.
-/

noncomputable section
namespace Bounds902.Sample
open Finset

variable {V : Type*} {R P U : Finset V} {n : ℕ}

def size (n : ℕ) (R : Finset V) : ℝ := (R.card.choose n : ℝ)
def avg (n : ℕ) (R : Finset V) (f : Finset V → ℝ) : ℝ :=
  (∑ U ∈ R.powersetCard n, f U) / size n R

theorem size_nonneg (n : ℕ) (R : Finset V) : 0 ≤ size n R := by
  unfold size
  positivity

theorem size_pos (le : n ≤ R.card) : 0 < size n R := by
  unfold size
  exact Nat.cast_pos.mpr (Nat.choose_pos le)

theorem avg_const (le : n ≤ R.card) (c : ℝ) : avg n R (fun _ => c) = c := by
  have h := size_pos le
  unfold avg
  rw [sum_const, nsmul_eq_mul, card_powersetCard]
  change size n R * c / size n R = c
  exact mul_div_cancel_left₀ c h.ne'

theorem avg_add (n : ℕ) (R : Finset V) (f g : Finset V → ℝ) :
    avg n R (fun U => f U + g U) = avg n R f + avg n R g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_mul (n : ℕ) (R : Finset V) (c : ℝ) (f : Finset V → ℝ) :
    avg n R (fun U => c*f U) = c*avg n R f := by
  simp only [avg,← mul_sum,mul_div_assoc]

theorem avg_sum {I : Type*} (n : ℕ) (R : Finset V) (s : Finset I)
    (f : Finset V → I → ℝ) :
    avg n R (fun U => ∑ i ∈ s, f U i) = ∑ i ∈ s, avg n R (fun U => f U i) := by
  simp only [avg]
  rw [sum_comm,Finset.sum_div]

theorem avg_comm (n : ℕ) (R P : Finset V) (f : Finset V → Finset V → ℝ) :
    avg n R (fun U => avg n P (f U)) =
    avg n P (fun W => avg n R (fun U => f U W)) := by
  simp only [avg,← Finset.sum_div]
  rw [sum_comm,div_right_comm]

theorem avg_mono {f g : Finset V → ℝ}
    (h : ∀ U ∈ R.powersetCard n, f U ≤ g U) : avg n R f ≤ avg n R g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (size_nonneg _ _)

theorem avg_le {f : Finset V → ℝ} {a : ℝ} (le : n ≤ R.card)
    (h : ∀ U ∈ R.powersetCard n, f U ≤ a) : avg n R f ≤ a :=
  (avg_mono (g := fun _ => a) h).trans_eq (avg_const le a)

theorem select {f : Finset V → ℝ} {a : ℝ} (le : n ≤ R.card)
    (h : avg n R f ≤ a) : ∃ U ∈ R.powersetCard n, f U ≤ a := by
  by_contra! bad
  have bigger : avg n R (fun _ => a) < avg n R f := by
    have ne : (R.powersetCard n).Nonempty := card_pos.mp
      (by rw [card_powersetCard]; exact Nat.choose_pos le)
    exact div_lt_div_of_pos_right (sum_lt_sum_of_nonempty ne bad) (size_pos le)
  rw [avg_const le] at bigger
  exact (not_lt_of_ge h) bigger

structure Rate where
  val : ℝ
  pos : 0 < val
  small : val < 1

variable [DecidableEq V]

def mass (P : Finset V) (w : V → Rate) (U : Finset V) : ℝ :=
  (∏ x ∈ U, (w x).val) * ∏ x ∈ P \ U, (1-(w x).val)

theorem mass_pos (P : Finset V) (w : V → Rate) (U : Finset V) : 0 < mass P w U :=
  mul_pos (prod_pos fun x _ => (w x).pos)
    (prod_pos fun x _ => sub_pos.mpr (w x).small)

theorem mass_sum (P : Finset V) (w : V → Rate) :
    ∑ U ∈ P.powerset, mass P w U = 1 := by
  unfold mass
  rw [← prod_add]
  simp

/-- Compare a uniform n-set of R with a Bernoulli sample on the possibly
smaller set P. A gate will ensure that the sample lies inside P. -/
def ratio (n : ℕ) (R P : Finset V) (w : V → Rate) (U : Finset V) : ℝ :=
  size n R * mass P w U

theorem ratio_pos (le : n ≤ R.card) (P : Finset V) (w : V → Rate) (U : Finset V) :
    0 < ratio n R P w U := mul_pos (size_pos le) (mass_pos _ _ _)

theorem restricted (le : n ≤ R.card) (w : V → Rate)
    (gate : Finset V → Prop) [DecidablePred gate]
    (hg : ∀ U ∈ R.powersetCard n, gate U → U ⊆ P) :
    avg n R (fun U => if gate U then ratio n R P w U else 0) ≤ 1 := by
  unfold avg ratio
  rw [← sum_filter, ← mul_sum, mul_div_cancel_left₀ _ (size_pos le).ne']
  have sub : (R.powersetCard n).filter gate ⊆ P.powerset := by
    intro U hu
    obtain ⟨h,h'⟩ := mem_filter.mp hu
    exact mem_powerset.mpr (hg U h h')
  exact (sum_le_sum_of_subset_of_nonneg sub
    (fun U _ _ => (mass_pos P w U).le)).trans_eq (mass_sum P w)

theorem fair (le : n ≤ R.card) (w : V → Rate) :
    avg n R (ratio n R R w) ≤ 1 := by
  simpa using restricted (P := R) le w (fun _ => True)
    (fun _ hu _ => (mem_powersetCard.mp hu).1)

def splitRate (P : Finset V) (p q : Rate) (x : V) : Rate := if x ∈ P then p else q

private theorem split_prod (U P : Finset V) (f : Rate → ℝ) (p q : Rate) :
    (∏ x ∈ U, f (splitRate P p q x)) =
      (f p)^(U ∩ P).card * (f q)^(U \ P).card := by
  rw [← prod_filter_mul_prod_filter_not U (fun x => x ∈ P)]
  congr 1
  · have eq : U.filter (fun x => x ∈ P) = U ∩ P := by ext; simp
    rw [← eq,← prod_const]
    exact prod_congr rfl fun x hx => by simp [splitRate, (mem_filter.mp hx).2]
  · have eq : U.filter (fun x => x ∉ P) = U \ P := by ext; simp
    rw [← eq,← prod_const]
    exact prod_congr rfl fun x hx => by simp [splitRate, (mem_filter.mp hx).2]

theorem mass_split (R U P : Finset V) (p q : Rate) :
    mass R (splitRate P p q) U =
      (p.val^(U ∩ P).card * q.val^(U \ P).card) *
      ((1-p.val)^((R \ U) ∩ P).card * (1-q.val)^((R \ U) \ P).card) := by
  exact congrArg₂ (· * ·) (split_prod U P Rate.val p q)
    (split_prod (R \ U) P (fun x => 1-x.val) p q)

end Bounds902.Sample
