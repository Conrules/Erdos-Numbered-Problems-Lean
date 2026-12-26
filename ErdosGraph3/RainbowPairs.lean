import ErdosGraph3.RainbowResilience

/-!
# Counting pairs of resilient poles

The deletion budget works in aggregate. For eight colours, agreement
at most 2d, and d >= 16u+47, at least d²/2 ordered pairs work for
every set of at most u forbidden middle vertices.
-/

noncomputable section
namespace Bounds811
open Finset
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] {c : V → V → A} {d u : ℕ} {x y : V}

def strongPairs (c : V → V → A) (u : ℕ) : Finset (V × V) :=
  univ.filter fun p => StrongPair c u p.1 p.2

@[simp] theorem mem_strong {p : V × V} : p ∈ strongPairs c u ↔ StrongPair c u p.1 p.2 := by
  simp [strongPairs]

theorem full_ban (hm : 0 < Fintype.card A) :
    ¬ Avoiding c x y univ := by
  rintro ⟨_,Z,sz,clean,_⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #Z by omega)
  exact (clean z hz).2.2 (mem_univ z)

private def tick {W : Type*} [DecidableEq W] (S : Finset W) (k : ℝ) (p : W) : ℝ :=
  if p ∈ S then k else 0

private theorem tick_sum {W : Type*} [DecidableEq W] [Fintype W]
    (S : Finset W) (k : ℝ) : ∑ p, tick S k p = k*#S := by
  unfold tick
  rw [← sum_filter]
  simp [mul_comm]

private theorem double_total {f : V × V → ℝ} (p : ∀ v, 0 ≤ f v) :
    offsum (fun x y => f (x,y)) ≤ ∑ z, f z := by
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => p (x,y)

private theorem indicator_bound (S : Finset (V × V)) :
    offsum (fun x y => if (x,y) ∈ S then (Fintype.card V:ℝ) else 0) ≤
      Fintype.card V*(#S:ℝ) := by
  have p : ∀ v, 0 ≤ tick S (Fintype.card V:ℝ) v := by
    intro v
    unfold tick
    split <;> positivity
  exact (double_total p).trans_eq (tick_sum _ _)

private theorem choose_ban (c : V → V → A) (u : ℕ) (hm : 0 < Fintype.card A) :
    ∀ x y, ∃ U : Finset V, ¬ Avoiding c x y U ∧
      (#U:ℝ) ≤ u + if (x,y) ∈ strongPairs c u then (Fintype.card V:ℝ) else 0 := by
    intro x y
    by_cases a : StrongPair c u x y
    · refine ⟨univ,full_ban hm,?_⟩
      rw [card_univ,if_pos (mem_strong.mpr a)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · unfold StrongPair at a
      push Not at a
      obtain ⟨U,lo,no⟩ := a
      refine ⟨U,no,(Nat.cast_le.mpr lo).trans (le_add_of_nonneg_right ?_)⟩
      split <;> positivity

theorem covering_bans (c : V → V → A) (u : ℕ) (hm : 0 < Fintype.card A) :
    ∃ U : V → V → Finset V, (∀ x y, ¬ Avoiding c x y (U x y)) ∧
      offsum (fun x y => (#(U x y):ℝ)) ≤
        offsum (fun _ _ : V => (u:ℝ)) + Fintype.card V*(#(strongPairs c u):ℝ) := by
  choose U no bound using choose_ban c u hm
  refine ⟨U,no,?_⟩
  apply (offsum_mono (fun x y _ => bound x y)).trans
  rw [offsum_add]
  apply add_le_add le_rfl
  exact indicator_bound _

theorem many_K24 [Nonempty V] (h : Balanced c d) (m : Fintype.card A = 8)
    (hd : 16*u+47 ≤ d) (small : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) :
    d^2 ≤ 2*#(strongPairs c u) := by
  obtain ⟨U,no,upper⟩ := covering_bans c u (by omega)
  rw [h.off_const] at upper
  have a : ∀ x y, x ≠ y → T c x y ≤ 2*(d:ℝ)+1 := by
    intro x y ne
    exact add_le_add_left (by exact_mod_cast small x y ne) _
  have low := deletion_bound h (by omega) (by rw [m]; decide) (by omega) a U no
  rw [m] at low upper
  push_cast at low upper
  have pos : 0 < (Fintype.card V:ℝ) := by positivity
  have l : 16*(u:ℝ)+47 ≤ d := by exact_mod_cast hd
  have z := mul_le_mul_of_nonneg_left l (show 0 ≤ (Fintype.card V:ℝ)*d by positivity)
  have result : (d:ℝ)^2 ≤ 2*(#(strongPairs c u):ℝ) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [z,upper,low]
  exact_mod_cast result

#print axioms many_K24
end Bounds811
