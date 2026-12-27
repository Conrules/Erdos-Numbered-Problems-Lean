import ErdosGraph3.OddSharpWinner

/-!
# A finite race among coordinates

An event (w,s) has time den(s)/μ(w). Removing a latest event
produces a finite induction even when some times coincide.
At each other coordinate z the number of earlier events is
at most μ(z) times the current time.
-/

namespace Bounds609.Race
open Finset Sample
noncomputable section

variable {V : Type*} [DecidableEq V] {L : ℕ}

def earlier (E : Finset (V × Fin L)) (z : V) :=
  univ.filter fun j => (z,j) ∈ E

theorem earlier_insert (E : Finset (V × Fin L)) (w z : V) (s : Fin L) :
    earlier (insert (w,s) E) z = if z = w then insert s (earlier E z) else earlier E z := by
  ext j
  by_cases h : z = w <;> simp [earlier,h]

def time (μ : V → ℝ) (e : V × Fin L) := den e.2 / μ e.1

omit [DecidableEq V] in
theorem count_den (F : Finset (Fin L)) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ j ∈ F, den j ≤ r) : (F.card:ℝ) ≤ r := by
  rcases eq_empty_or_nonempty F with h|h
  · simpa [h]
  obtain ⟨t,ht,hmax⟩ := exists_max_image F Fin.val h
  have hi : F.image Fin.val ⊆ range (t.val+1) := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (Nat.lt_succ_of_le (hmax j hj))
  have hb := card_le_card hi
  rw [card_image_of_injective _ Fin.val_injective,card_range] at hb
  exact le_trans (by unfold den; exact_mod_cast hb) (hf t ht)

theorem count_time (μ : V → ℝ) (hμ : ∀ z, 0 ≤ μ z) (E : Finset (V × Fin L)) (w : V)
    (s : Fin L) (hw : 0 < μ w) (hp : ∀ e ∈ E, 0 < μ e.1)
    (ht : ∀ e ∈ E, time μ e ≤ time μ (w,s)) (z : V) :
    ((earlier E z).card:ℝ) ≤ μ z * den s / μ w := by
  refine count_den _ (div_nonneg (mul_nonneg (hμ z) (den_pos _).le) hw.le) ?_
  intro j hj
  have h : (z,j) ∈ E := (mem_filter.mp hj).2
  have hz : 0 < μ z := hp _ h
  have hb : den j / μ z ≤ den s / μ w := ht _ h
  rw [div_le_iff₀ hz] at hb
  exact hb.trans_eq (by ring)

def credit (C D : ℝ) (E : Finset (V × Fin L)) (z : V) :=
  ((L:ℝ) + C - D * (earlier E z).card) / L

theorem credit_nonneg (E : Finset (V × Fin L)) (z : V) {C D : ℝ}
    (hc : 0 ≤ C) (hd : D ≤ 1) : 0 ≤ credit C D E z := by
  have hk : ((earlier E z).card:ℝ) ≤ L := by
    exact_mod_cast (show (earlier E z).card ≤ L by simpa using card_le_univ (earlier E z))
  exact div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) (earlier E z).card]) (by positivity)

variable [Fintype V]

theorem credit_drop (E : Finset (V × Fin L)) (w : V) (s : Fin L)
    (he : (w,s) ∉ E) (C D : ℝ) :
    (∏ z, credit C D E z) - (∏ z, credit C D (insert (w,s) E) z) =
    D / L * ∏ z ∈ univ.erase w, credit C D E z := by
  have h (z : V) (hz : z ∈ univ.erase w) :
      credit C D (insert (w,s) E) z = credit C D E z := by
    simp only [credit,earlier_insert,if_neg (mem_erase.mp hz).1]
  have hn : s ∉ earlier E w := by simpa [earlier] using he
  rw [← mul_prod_erase _ _ (mem_univ w),← mul_prod_erase _ (credit C D (insert (w,s) E))
    (mem_univ w),prod_congr rfl h,← sub_mul]
  congr 1
  simp only [credit,earlier_insert,if_true,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
  ring

#print axioms count_time
#print axioms credit_drop
end
end Bounds609.Race
