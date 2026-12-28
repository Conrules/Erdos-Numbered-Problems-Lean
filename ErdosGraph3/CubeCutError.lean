import ErdosGraph3.CubeCutVote

/-!
# Directional loss from crossing the cut

The fluctuation term is paid only when the pivot is absent.
Toggling the pivot leaves the fluctuation unchanged, so this
saves an exact factor of two.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {f : Rules V}

namespace Block
variable (A : Block I)

def fluct (x : Finset V) := if A.p ∈ x then 0 else variation A.lo A.hi x

theorem cut_error (h : SideSymmetric I f) {s : ℕ} (hl : A.lo.card = s) (hr : A.hi.card = s)
    (x : Finset V) :
    2 * (s : ℝ) * lower f A.p x ≤
      2 * (A.tally (Seen I f A.p) x * lower f A.p x) + A.fluct x +
      2 * ∑ b ∈ A.hi, ind (SplitAt I f A.p b x) := by
  have nn : 0 ≤ ∑ b ∈ A.hi, ind (SplitAt I f A.p b x) := sum_nonneg fun _ _ => ind_nn _
  by_cases u : A.p ∈ x
  · simp only [lower,fluct,if_pos u,mul_zero,zero_add]
    positivity
  obtain ⟨q,e⟩ := A.model_error x h u
  let t := A.tally (Seen I f A.p) x
  let m := A.model x (Seen I f A.p x) q
  have v : |2 * (m - s)| ≤ A.fluct x := by
    rw [fluct,if_neg u]
    exact A.model_bound x hl hr _ _
  have w : |2 * (s-t)| ≤ A.fluct x + 2 * ∑ b ∈ A.hi, ind (SplitAt I f A.p b x) := by
    rw [abs_mul,abs_sub_comm,← abs_mul,show 2*(t-s) = 2*(m-s) + 2*(t-m) by ring]
    refine (abs_add_le _ _).trans (add_le_add v ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left e (by norm_num)
  have d : 2 * (s-t) * lower f A.p x ≤
      A.fluct x + 2 * ∑ b ∈ A.hi, ind (SplitAt I f A.p b x) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (lower_abs _ _ _)).trans w
  dsimp only [t] at d
  linarith only [d]

variable [Fintype V]

theorem fluct_mean :
    2 * (uniform V).E A.fluct = (uniform V).E (variation A.lo A.hi) := by
  have e (x : Finset V) : A.fluct x + A.fluct (toggle A.p x) = variation A.lo A.hi x := by
    have v (L : Finset V) (l : L ⊆ A.axes) :
        totalSpin L (toggle A.p x) = totalSpin L x :=
      sum_congr rfl fun _ ha => spin_other (A.axis (l ha)).2 x
    have r : variation A.lo A.hi (toggle A.p x) = variation A.lo A.hi x := by
      rw [variation,variation,v _ subset_union_left,v _ subset_union_right]
    rw [fluct,fluct,r]
    by_cases h : A.p ∈ x <;> simp [toggle,h]
  have t := (uniform V).congr e
  rwa [(uniform V).add,mean_toggle,← two_mul] at t

theorem cut_cost (h : SideSymmetric I f) (q : SquareFree I f) :
    (uniform V).E (fun x => A.tally (Seen I f A.p) x * lower f A.p x) ≤
      A.hi.card * (2 * (uniform V).E (fun x => ind (FirstHit I f A.p x))) := by
  let p := Seen I f A.p
  have l (a : V) (ha : a ∈ A.lo) :
      (uniform V).E (fun x => vote p a x * lower f A.p x) ≤ 0 := by
    have t := selected f (A.low _ ha).2.ne p (fun _ => False)
      (fun _ u t v z w => Seen.blocks h q A.pin (mem_pre.mpr (A.low _ ha)) t ⟨v,u,z,w⟩)
    simpa only [ind,if_false,(uniform V).const,mul_zero] using t
  have r (a : V) (ha : a ∈ A.hi) :
      (uniform V).E (fun x => vote (fun y => ¬p y) a x * lower f A.p x) ≤
        2 * (uniform V).E (fun x => ind (FirstHit I f A.p x)) :=
    selected f (A.high _ ha).2.ne' _ _ (fun _ u t v z w =>
      ⟨t,a,mem_post.mpr (A.high _ ha),v,u,z,w⟩)
  change (uniform V).E (fun x => A.tally p x * lower f A.p x) ≤ _
  simp only [tally,add_mul,sum_mul,(uniform V).add]
  rw [mean_sum A.lo (fun a x => vote p a x * lower f A.p x),
      mean_sum A.hi (fun a x => vote (fun y => ¬p y) a x * lower f A.p x)]
  exact (add_le_add (sum_nonpos l) (sum_le_sum r)).trans_eq
    (by rw [zero_add,sum_const,nsmul_eq_mul])

theorem cut_bias (h : SideSymmetric I f) (q : SquareFree I f) (c : Blind I f)
    {s : ℕ} (hl : A.lo.card = s) (hr : A.hi.card = s) :
    (s : ℝ) * bias f A.p ≤
      s * (4 * (uniform V).E (fun x => ind (FirstHit I f A.p x)) +
           2 * (uniform V).E (fun x => ind (Crossing I f A.p x))) +
      (uniform V).E (variation A.lo A.hi) / 2 := by
  have t := (uniform V).mono (A.cut_error h hl hr)
  rw [(uniform V).left,(uniform V).add,(uniform V).add,(uniform V).left,(uniform V).left,
    mean_sum A.hi (fun b x => ind (SplitAt I f A.p b x))] at t
  have w := sum_le_sum (s := A.hi) (fun b hb => split_mean h A.pin (mem_post.mpr (A.high b hb)))
  rw [sum_const,nsmul_eq_mul,hr] at w
  have u := A.cut_cost h q
  rw [hr] at u
  linear_combination t + 2 * w + 2 * u - (s : ℝ) * lower_mean c A.pin + A.fluct_mean/2

end Block

#print axioms Block.cut_error
#print axioms Block.fluct_mean
#print axioms Block.cut_bias
end Bounds86
