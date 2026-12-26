import ErdosGraph3.BooksHarmonic

/-!
# Crossing a doubling point in two duplications

Find the last affordable order y in [m,2m], retaining m as a fallback.
If x is the first unsuccessful start after y, its witness n must
overshoot 2m. Pad from y to x (or a little further), so n is at most
double the padded order. The intermediate starts pay for the padding.
-/

noncomputable section
namespace Bounds600
open Finset Filter
open scoped Classical
variable {m y x z n : ℕ} {P : ℕ → Prop} {b : ℕ → ℝ}

theorem last_cheap (hm : 0 < m) (B : ℝ) (hB : 0 ≤ B) :
    ∃ y ∈ Icc m (2*m), (1-B)*density m 2 ≤ density y 2 ∧
      ∀ n : ℕ, y < n → (gap n 2:ℝ) ≤ B*F n 2 → 2*m < n := by
  let s := (Icc m (2*m)).filter (fun i => i = m ∨ (gap i 2:ℝ) ≤ B*F i 2)
  have non : s.Nonempty := ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,Or.inl rfl⟩⟩
  let y := s.max' non
  obtain ⟨mem,cheap⟩ := mem_filter.mp (s.max'_mem non)
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  refine ⟨y,mem,?_,?_⟩
  · rcases cheap with eq | sm
    · change y = m at eq
      rw [eq]
      exact mul_le_of_le_one_left (density_nonneg _ _) (by linarith)
    · simpa only [damage_two,sub_zero] using transport hm lo hi hB sm
  · intro n yn low
    by_contra! bad
    exact yn.not_ge (le_max' s n (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨lo.trans yn.le,bad⟩,Or.inr low⟩))

theorem first_failure (le : y ≤ 2*m) (P : ℕ → Prop) :
    ∃ x ∈ Icc y (2*m), (∀ i ∈ Ioo y x, P i) ∧ (x = 2*m ∨ y < x ∧ ¬P x) := by
  let s := (Icc y (2*m)).filter (fun i => i = 2*m ∨ y < i ∧ ¬P i)
  have non : s.Nonempty := ⟨2*m,mem_filter.mpr ⟨mem_Icc.mpr ⟨le,le_rfl⟩,Or.inl rfl⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp (s.min'_mem non)
  refine ⟨_,a,?_,b⟩
  intro i hi
  obtain ⟨lo,up⟩ := mem_Ioo.mp hi
  by_contra bad
  exact up.not_ge (min'_le s i (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨lo.le,up.le.trans (mem_Icc.mp a).2⟩,Or.inr ⟨lo,bad⟩⟩))

theorem crossing (hm : 0 < m) (B : ℝ) (hB : 0 ≤ B)
    (dec : ∀ i ≥ m, b i ≤ B) (W : ℕ → ℕ) :
    ∃ y ∈ Icc m (2*m), ∃ x ∈ Icc y (2*m),
      (∀ i ∈ Ioo y x, Strong 2 b (fun i => 2*(i+W i)) i) ∧
      (1-B)*density m 2 ≤ density y 2 ∧
      ∃ n ≥ 2*m, ∃ z ∈ Icc x (x+W x),
        (1-B)*density z 2 ≤ density n 2 := by
  obtain ⟨y,mem,bound,high⟩ := last_cheap hm B hB
  obtain ⟨my,ym⟩ := mem_Icc.mp mem
  obtain ⟨x,hx,success,stop⟩ := first_failure ym (Strong 2 b (fun i => 2*(i+W i)))
  obtain ⟨yx,xm⟩ := mem_Icc.mp hx
  refine ⟨y,mem,x,hx,success,bound,?_⟩
  rcases stop with eq | ⟨lt,bad⟩
  · exact ⟨x,eq.ge,x,mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩,
      mul_le_of_le_one_left (density_nonneg _ _) (by linarith only [hB])⟩
  · unfold Strong at bad
    push Not at bad
    obtain ⟨n,xn,ne,small⟩ := bad
    have cheap := small.trans (mul_le_mul_of_nonneg_right (dec x (by omega)) (Nat.cast_nonneg _))
    have mn := high n (by omega) cheap
    let z := min n (x+W x)
    have pz : 0 < z := by unfold z; omega
    have zn : z ≤ n := min_le_left _ _
    have nz : n ≤ 2*z := by unfold z; omega
    refine ⟨n,mn.le,z,mem_Icc.mpr ⟨by unfold z; omega,min_le_right _ _⟩,?_⟩
    simpa only [damage_two,sub_zero] using transport pz zn nz hB cheap

theorem chain_cost {a b c s t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ab : (1-s)*a ≤ b) (bc : (1-t)*b ≤ c) :
    (1-(s+t))*a ≤ c := by
  rcases le_total t 1 with le | ge
  · linarith only [mul_le_mul_of_nonneg_left ab (sub_nonneg.mpr le),bc,
      mul_nonneg (mul_nonneg hs ht) ha]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha).trans hc

#print axioms crossing
end Bounds600
