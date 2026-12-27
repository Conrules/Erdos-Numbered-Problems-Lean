import ErdosGraph3.OddFixed

/-!
# A single expansion over words of matrix indices

The blank letter carries the identity. The other letters give
a signed contraction, with one scalar from each endpoint.
-/

namespace Bounds609.Fixed
open Matrix Finset
noncomputable section

variable {ι I V Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype Θ] [DecidableEq Θ]

abbrev Word (ι Θ : Type*) := ι → Option Θ
def blank : Word ι Θ := fun _ => none
def letter (h : Θ → ℝ) : Option Θ → ℝ
  | none => 1
  | some t => h t

def op (H : Θ → Matrix I I ℝ) : Option Θ → Matrix I I ℝ
  | none => 1
  | some t => -H t

def coeff (a : ι → V → Θ → ℝ) (t : Word ι Θ) (x : V) := ∏ i, letter (a i x) (t i)
def action (H : ι → Θ → Matrix I I ℝ) (t : Word ι Θ) :=
  kron fun i => op (H i) (t i)

def insertion (H : ι → Θ → Matrix I I ℝ) (a b : ι → V → Θ → ℝ) (i : ι) (x y : V) :=
  ∑ t, (a i x t * b i y t) • H i t

def joint (H : ι → Θ → Matrix I I ℝ) (a b : ι → V → Θ → ℝ) (x y : V) :=
  kron fun i => (1 : Matrix I I ℝ) - insertion H a b i x y

variable (H : ι → Θ → Matrix I I ℝ) (a b : ι → V → Θ → ℝ)

omit [DecidableEq ι] [Fintype Θ] [DecidableEq Θ] in
theorem coeff_blank (x : V) : coeff a blank x = 1 := by simp [coeff,blank,letter]

omit [Fintype Θ] [DecidableEq Θ] in
theorem action_blank : action H blank = 1 := by simp [action,blank,op,kron_one]

omit [Fintype Θ] [DecidableEq Θ] in
theorem action_bnd (hb : ∀ i t, Bnd (H i t) 1) (t : Word ι Θ) :
    Bnd (action H t) 1 := by
  have h := bnd_kron (univ : Finset ι) (fun i => op (H i) (t i)) (fun _ => 1)
    (fun i hi => absurd (mem_univ i) hi)
    (fun i _ => by cases t i with
      | none => exact bnd_one
      | some j => exact (hb i j).neg) (by intros; norm_num)
  simpa [action] using h

omit [Fintype I] [DecidableEq Θ] in
theorem expand (x y : V) :
    joint H a b x y = ∑ t, (coeff a t x * coeff b t y) • action H t := by
  have he (i : ι) : (1 : Matrix I I ℝ) - insertion H a b i x y =
      ∑ j, (letter (a i x) j * letter (b i y) j) • op (H i) j := by
    simp [Fintype.sum_option,letter,op,insertion,sub_eq_add_neg,sum_neg_distrib]
  unfold joint
  simp_rw [he]
  ext f g
  simp only [kron,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,action,coeff]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro t _
  simp only [prod_mul_distrib]

theorem weight (x : V) :
    (∑ t ∈ ({blank}ᶜ : Finset (Word ι Θ)), coeff a t x ^ 2) =
      ∏ i, (1 + ∑ j, a i x j ^ 2) - 1 := by
  have h : (∑ t, coeff a t x ^ 2) = ∏ i, ∑ j, letter (a i x) j ^ 2 := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun t _ => (prod_pow _ _ _).symm
  rw [Fintype.sum_eq_add_sum_compl (blank : Word ι Θ)] at h
  simp only [coeff_blank,one_pow,Fintype.sum_option,letter] at h
  linarith

#print axioms expand
#print axioms weight
end
end Bounds609.Fixed
