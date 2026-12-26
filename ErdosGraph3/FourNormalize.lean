import ErdosGraph3.FourFlags

/-!
# Relabelling at most six colours

Move the first entry to 0, the second into {0,1}, and so on. All
finite checks in this proof are on initial segments of the palette.
-/

namespace Bounds811.Four

private def place (i x : C) : Equiv.Perm C :=
  if i < x then Equiv.swap i x else Equiv.refl _

private theorem place_le (i x : C) : place i x x ≤ i := by
  unfold place
  split
  · simp
  · exact le_of_not_gt (by assumption)

private theorem place_fix {y i : C} (x : C) (h : y < i) : place i x y = y := by
  unfold place
  split
  next lt => exact Equiv.swap_apply_of_ne_of_ne h.ne (h.trans lt).ne
  · rfl

private theorem arrange (v : Fin 6 → C) (n : ℕ) (hn : n ≤ 6) :
    ∃ σ : Equiv.Perm C, ∀ i : Fin 6, i.val < n → (σ (v i)).val ≤ i.val := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨σ,h⟩ := ih (by omega)
    let j : Fin 6 := ⟨n,by omega⟩
    let k : C := ⟨n,by omega⟩
    refine ⟨σ.trans (place k (σ (v j))),?_⟩
    intro i hi
    by_cases e : i.val = n
    · have ij : i = j := Fin.ext e
      rw [ij]
      exact place_le k (σ (v j))
    have l : i.val < n := by omega
    have a : σ (v i) < k := show (σ (v i)).val < n from lt_of_le_of_lt (h i l) l
    change (place k (σ (v j)) (σ (v i))).val ≤ i.val
    rw [place_fix _ a]
    exact h i l

theorem normalize (a b c d e f : C) :
    ∃ σ : Equiv.Perm C, σ a ≤ 0 ∧ σ b ≤ 1 ∧ σ c ≤ 2 ∧ σ d ≤ 3 ∧ σ e ≤ 4 ∧ σ f ≤ 5 := by
  obtain ⟨σ,h⟩ := arrange (fun i => match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) 6 le_rfl
  exact ⟨σ,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide)⟩

def up {n : ℕ} (h : n ≤ 11) (i : Fin n) : C := Fin.castLE h i

theorem lowered (x k : C) (hx : x ≤ k) :
    ∃ i : Fin (k.val+1), up k.isLt i = x := by
  exact ⟨⟨x.val,Nat.succ_le_succ hx⟩,rfl⟩

end Bounds811.Four
