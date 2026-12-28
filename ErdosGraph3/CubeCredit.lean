import ErdosGraph3.CubeStateFace
import ErdosGraph3.CubeStability

/-!
# Discounting instabilities in a directional bias estimate

Each exceptional input is charged according to a fixed terminal
dimension B. The resulting score is bounded above and passes
through the restriction operation in expectation. These two facts
allow the same discount to be used at every Ramsey step.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {I : Finset V} {N B : ℕ}
  {f : Rules V} {bad : ArrayOf V Prop}

def flags (I : Finset V) (bad : ArrayOf V Prop) (x : Finset V) :=
  ∃ i ∈ I, bad i x

def risk (bad : ArrayOf V Prop) (i : V) :=
  (uniform V).E fun x => ind (bad i x)

def credit (N B : ℕ) (f : Rules V) (bad : ArrayOf V Prop) (i : V) :=
  (N : ℝ) * bias f i - penalty N B * risk bad i

theorem credit_le (N B : ℕ) (f : Rules V) (bad : ArrayOf V Prop) (i : V) :
    credit N B f bad i ≤ N := by
  have q : 0 ≤ risk bad i := (uniform V).nnE fun _ => ind_nn _
  exact (sub_le_self _ (mul_nonneg (penalty_nn N B) q)).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (bias_le _ _))

theorem flags_union (I : Finset V) (bad : ArrayOf V Prop) :
    (uniform V).E (fun x => ind (flags I bad x)) ≤ ∑ i ∈ I, risk bad i := by
  have e (x : Finset V) : ind (flags I bad x) ≤ ∑ i ∈ I, ind (bad i x) := by
    have nn (i : V) (_ : i ∈ I) := ind_nn (bad i x)
    by_cases t : flags I bad x
    · obtain ⟨i,hi,a⟩ := t
      exact (ind_le _).trans ((show (1 : ℝ) = ind (bad i x) by simp [ind,a]).trans_le
        (single_le_sum nn hi))
    · rw [ind,if_neg t]
      exact sum_nonneg nn
  exact ((uniform V).mono e).trans_eq (mean_sum I (fun i x => ind (bad i x)))

theorem credit_sum (I : Finset V) (N B : ℕ) (f : Rules V) (bad : ArrayOf V Prop) :
    ∑ i ∈ I, credit N B f bad i =
      (N : ℝ) * (∑ i ∈ I, bias f i) - penalty N B * (∑ i ∈ I, risk bad i) := by
  simp only [credit,sum_sub_distrib,← mul_sum]

variable [LinearOrder V]

theorem mean_credit (I : Finset V) (N B : ℕ) (f : Rules V) (bad : ArrayOf V Prop) :
    (uniform V).E (fun x => ∑ i ∈ I, credit N B (pin I f x) (pinBad I bad x) i) =
      ∑ i ∈ I, credit N B f bad i := by
  rw [mean_sum I (fun i x => credit N B (pin I f x) (pinBad I bad x) i)]
  refine sum_congr rfl ?_
  intro i _
  have e : (uniform V).E (fun x => risk (pinBad I bad x) i) = risk bad i :=
    resample I (fun x => ind (bad i x))
  simp only [credit,(uniform V).sub,(uniform V).left,bias_pin,e]

theorem side_mass (pn : 0 < N) (u : N * limit 0 N ≤ I.card)
    (h : Blind I f) (q : SquareFree I f) (s : SideSymmetric I f) :
    (N : ℝ) * (∑ i ∈ I, bias f i) ≤ 8 * I.card := by
  have nn : 0 < (N : ℝ) := by exact_mod_cast pn
  have t : 6 < (N : ℝ) * (7 / N) := by rw [mul_div_cancel₀ _ nn.ne']; norm_num
  have y : (exceptional N I f).card < limit 0 N := by
    rw [limit]
    exact side_symmetric_bound s q h pn t (filter_subset _ _)
      (fun i hi => (div_le_iff₀' nn).mpr (mem_filter.mp hi).2)
  have c : (N : ℝ) * limit 0 N ≤ I.card := by exact_mod_cast u
  linarith only [sum_upper y,c]

#print axioms flags_union
#print axioms mean_credit
#print axioms side_mass
end Bounds86
