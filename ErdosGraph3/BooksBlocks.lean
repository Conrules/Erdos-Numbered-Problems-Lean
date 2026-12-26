import ErdosGraph3.BooksDrift

/-!
# Charging an entire interval to its starting point

A block of candidate starting points is chosen so that the next block
is disjoint from it, even if we stop at the first order in the next
interval. A cheap point in every interval would allow indefinitely
many transports at a summable cost.
-/

noncomputable section
namespace Bounds600
open Filter Finset
variable {r : ℕ} {f : ℕ → ℝ}

/-- Every order from x to u x has a gap larger than b x times its
extremal edge count. -/
def Strong (r : ℕ) (b : ℕ → ℝ) (u : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ y : ℕ, x ≤ y → y ≤ u x → b x * F y r < gap y r

def block (m l : ℕ) := Ico (m+l) (m+2*l)

theorem block_mean (m : ℕ) {l : ℕ} (hl : 0 < l) (f : ℕ → ℝ) :
    ∃ x ∈ block m l, (l:ℝ)*f x ≤ ∑ i ∈ block m l, f i := by
  have size : #(block m l) = l := by unfold block; rw [Nat.card_Ico]; omega
  have non : (block m l).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,hmin⟩ := exists_min_image (block m l) f non
  refine ⟨x,hx,?_⟩
  calc
    _ = ∑ _i ∈ block m l, f x := by rw [sum_const,nsmul_eq_mul,size]
    _ ≤ _ := sum_le_sum hmin

theorem interval_criterion (hr : 2 ≤ r) (L : ℕ → ℕ)
    (b : ℕ → ℝ) (u : ℕ → ℕ) (bp : ∀ᶠ x in atTop, 0 ≤ b x)
    (pos : ∀ x, 0 ≤ f x) (hf : Summable f)
    (move : ∀ᶠ m in atTop, 0 < L m ∧ ∃ x ∈ block m (L m),
      ∀ y : ℕ, x ≤ y → y ≤ u x →
        m+2*L m ≤ y+L y ∧ y ≤ 2*m ∧
          damage m y r + b x ≤ ∑ i ∈ block m (L m), f i) :
    ∃ᶠ x in atTop, Strong r b u x := by
  by_contra fail
  have bad : ∀ᶠ x in atTop, ¬Strong r b u x := not_frequently.mp fail
  obtain ⟨N,beyond⟩ := eventually_atTop.mp (bad.and bp)
  refine no_summable_path hr (fun m => m+L m) (fun _ => Nat.le_add_right _ _) pos hf ?_
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,move] with m large pm a
  obtain ⟨pl,x,hx,step⟩ := a
  have lx := (mem_Ico.mp hx).1
  obtain ⟨miss,px⟩ := beyond x (by omega)
  unfold Strong at miss
  push Not at miss
  obtain ⟨y,le,hi,h⟩ := miss
  obtain ⟨stop,short,pay⟩ := step y le hi
  have sub : block m (L m) ⊆ Ico (m+L m) (y+L y) := by
    intro i h
    exact mem_Ico.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.trans_le stop⟩
  have full := pay.trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i))
  refine ⟨y,by omega,by omega,?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [full]) (density_nonneg m r)).trans
    (transport pm (by omega) short px h)

end Bounds600
