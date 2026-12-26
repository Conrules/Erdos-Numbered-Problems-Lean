import ErdosGraph3.BooksBlocks
import ErdosGraph3.BooksPadding

/-!
# Intervals whose starting points have divergent harmonic sum

If an entire block of candidate starting points works, transport
by adding isolated vertices. Its cost can be charged to the reciprocal
sum over the successful starts. Otherwise a cheap point in one of the
intervals gives the next step by duplication.
-/

noncomputable section
namespace Bounds600
open Finset Filter
open scoped Classical
variable {r m l : ℕ} {f : ℕ → ℝ}

def mass (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1/(x:ℝ) else 0
def Rich (P : ℕ → Prop) : Prop := ¬Summable (mass P)

theorem mass_nonneg (P : ℕ → Prop) (x : ℕ) : 0 ≤ mass P x := by
  unfold mass
  split <;> positivity

theorem Rich.frequently {P : ℕ → Prop} (h : Rich P) : ∃ᶠ x in atTop, P x := by
  by_contra bad
  apply h
  rw [summable_congr_atTop (g₁ := fun _ => (0:ℝ)) ?_]
  · exact summable_zero
  · filter_upwards [not_frequently.mp bad] with n hn
    simp [mass,hn]

theorem Rich.mono {P Q : ℕ → Prop} (h : Rich P)
    (sub : ∀ᶠ x in atTop, P x → Q x) : Rich Q := by
  intro finite
  apply h
  rw [summable_congr_atTop (g₁ := fun i => min (mass P i) (mass Q i)) ?_]
  · exact Summable.of_nonneg_of_le (fun i => le_min (mass_nonneg _ _) (mass_nonneg _ _))
      (fun i => min_le_right _ _) finite
  filter_upwards [sub] with i hi
  symm
  apply min_eq_left
  unfold mass
  split
  next e => simp [hi e]
  · split <;> positivity

private theorem pay_good (hm : 0 < m) (P : ℕ → Prop)
    (all : ∀ x ∈ block m l, P x) (fp : ∀ i, 0 ≤ f i) :
    2*(((m+l:ℕ):ℝ)-m)/(m+l:ℕ) ≤ ∑ i ∈ block m l, (f i + 4*mass P i) := by
  have size : #(block m l) = l := by unfold block; rw [Nat.card_Ico]; omega
  have pm : (0:ℝ) < m := by positivity
  calc
    _ = ∑ _i ∈ block m l, 2/((m+l:ℕ):ℝ) := by
      rw [sum_const,nsmul_eq_mul,size]
      push_cast
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      have pi : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      have a : (i:ℝ) ≤ 2*((m+l:ℕ):ℝ) :=
        by exact_mod_cast (show i ≤ 2*(m+l) by omega)
      rw [mass, if_pos (all i hi),← mul_div_assoc,mul_one]
      apply le_add_of_nonneg_of_le (fp i)
      rw [div_le_div_iff₀ (by positivity) pi]
      linarith only [a]

theorem harmonic_criterion (hr : 2 ≤ r) (L : ℕ → ℕ)
    (b : ℕ → ℝ) (u : ℕ → ℕ) (bp : ∀ x, 0 ≤ b x)
    (pos : ∀ i, 0 ≤ f i) (hf : Summable f)
    (step : ∀ᶠ m in atTop, 0 < L m ∧ (∀ y ≥ m, L m ≤ L y) ∧
      ∀ x ∈ block m (L m), ∀ y : ℕ, x ≤ y → y ≤ u x →
        y ≤ 2*m ∧ damage m y r + b x ≤ ∑ i ∈ block m (L m), f i) :
    Rich (Strong r b u) := by
  intro bad
  let P := Strong r b u
  let g := fun i => f i + 4*mass P i
  have gs : Summable g := hf.add (bad.mul_left 4)
  have gp : ∀ i, 0 ≤ g i := fun i =>
    add_nonneg (pos i) (mul_nonneg (by norm_num) (mass_nonneg P i))
  refine no_summable_path hr (fun m => m+L m) (fun _ => Nat.le_add_right _ _) gp gs ?_
  filter_upwards [step,eventually_gt_atTop 0] with m hp pm
  obtain ⟨len,mono,test⟩ := hp
  have extend : ∀ y ≥ m+L m, m+L m ≤ y+L y ∧
      (∑ i ∈ block m (L m), g i) ≤ ∑ i ∈ Ico (m+L m) (y+L y), g i := by
    intro y hy
    have le := mono y (by omega)
    refine ⟨by omega,sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => gp i)⟩
    intro i hi
    obtain ⟨l,h⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨l,by omega⟩
  by_cases all : ∀ x ∈ block m (L m), P x
  · have cost := (pay_good pm P all pos).trans (extend _ le_rfl).2
    refine ⟨m+L m,by omega,(extend _ le_rfl).1,?_⟩
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left cost 1)
      (density_nonneg _ _)).trans (pad_density pm (Nat.le_add_right _ _) r)
  · push Not at all
    obtain ⟨x,hx,h⟩ := all
    unfold P Strong at h
    push Not at h
    obtain ⟨y,xy,ye,small⟩ := h
    obtain ⟨cap,cost⟩ := test x hx y xy ye
    have ge := (mem_Ico.mp hx).1.trans xy
    have high : (∑ i ∈ block m (L m), f i) ≤ ∑ i ∈ block m (L m), g i :=
      sum_le_sum fun i _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (mass_nonneg P i))
    have full := cost.trans (high.trans (extend y ge).2)
    refine ⟨y,by omega,(extend y ge).1,?_⟩
    exact (mul_le_mul_of_nonneg_right (by linarith only [full]) (density_nonneg m r)).trans
      (transport pm (by omega) cap (bp x) small)

#print axioms harmonic_criterion
end Bounds600
