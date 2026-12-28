import ErdosGraph3.CubeWindowCell

/-!
# An obstruction to packing cheap windows

At N² ordered pivots with directional biases at least 11/N, the
sum of the mean pressures is at least 2N. Its second moment would
be at most (7/2)N² if every pivot were cheap and all conditional
pair products cost at most 2/N².
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

variable {V : Type*} [LinearOrder V] [Fintype V] {I J : Finset V}
  {N : ℕ} {f : Rules V} {A B : Cell I}

def Small (N : ℕ) (I : Finset V) (f : Rules V) :=
  Control I f fun _ _ => 2 / (N : ℝ)^2

def Rich (N : ℕ) (I : Finset V) (f : Rules V) :=
  ∀ i ∈ I, 11 ≤ (N : ℝ) * bias f i

theorem Small.restrict (h : Small N I f) (t : J ⊆ I) : Small N J f :=
  Control.restrict h t

omit [LinearOrder V] in
theorem Rich.restrict (h : Rich N I f) (t : J ⊆ I) : Rich N J f :=
  fun i hi => h i (t hi)

theorem cheap_pair (p : 0 < N) (h : Small N I f) (a : A.Cheap f N)
    (b : B.Cheap f N) (c : Apart A.span B.span) :
    (uniform V).E (fun x => A.value f N x * B.value f N x) ≤ (5/2) / (N : ℝ)^2 := by
  have v := h A.zone A.sub B.zone B.sub (Cell.separated c) _ A.center _ B.center
  have t := (A.slot.soft_pressure_pair (reduced_valid I f N) (Cell.order c) p a.r b.l).trans
    (paid_cross p A.sub B.sub A.center B.center f)
  apply t.trans
  have pn : 0 < (N : ℝ)^2 := by positivity
  rw [le_div_iff₀ pn]
  rw [le_div_iff₀ pn] at v
  have s := a.small
  have r := b.small
  unfold Cell.jump at s r
  linarith only [v,s,r]

theorem no_pack (p : 0 < N) (b : Blind I f) (h : Small N I f) (r : Rich N I f)
    {T : Finset (Cell I)} (s : T.card = N^2) (a : ∀ A ∈ T, A.Cheap f N)
    (ord : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Apart A.span B.span ∨ Apart B.span A.span) :
    False := by
  let d := (5/2) / (N : ℝ)^2
  let g (A : Cell I) := A.value f N
  have q (A : Cell I) (ha : A ∈ T) (B : Cell I) (hb : B ∈ T) (ne : A ≠ B) :
      2 * (uniform V).E (fun x => g A x * g B x) ≤ d + d := by
    rw [← two_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases ord A ha B hb ne with t|t
    · exact cheap_pair p h (a _ ha) (a _ hb) t
    · simp only [mul_comm (g A _)]
      exact cheap_pair p h (a _ hb) (a _ ha) t
  have z := mean_diagonal T g (fun _ => d) (fun _ _ => by unfold d; positivity)
    (fun A ha => (a A ha).unit p) q
  rw [sum_const,nsmul_eq_mul,s,Nat.cast_pow,show (N : ℝ)^2 * d = 5/2 from
    mul_div_cancel₀ _ (by positivity)] at z
  have y := sum_le_sum (s := T) (fun A ha => (a A ha).large p b (r _ A.slot.pin))
  rw [sum_const,nsmul_eq_mul,s,Nat.cast_pow,← mul_sum] at y
  have v : 2*(N : ℝ) ≤ ∑ A ∈ T, (uniform V).E (g A) := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (N : ℝ))).mp
    unfold g
    linarith only [y]
  nlinarith only [z,pow_le_pow_left₀ (by positivity) v 2,
    show 0 < (N : ℝ)^2 by positivity]

end Window

#print axioms Window.cheap_pair
#print axioms Window.no_pack
end Bounds86
