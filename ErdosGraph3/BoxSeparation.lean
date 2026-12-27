import ErdosGraph3.BoxLabels

/-!
# Separation across adjacent layers and within each layer

The equal-count case compares the first differing auxiliary bit.
For unequal counts the level selected by Euclidean division is
reached at an upward step, so the two bits there are 0 and 1.
-/

namespace Bounds609.Box
variable {t r a : ℕ} {s s' : ℤ} {b b' : Bits t} {e e' : Bits r}

theorem up (m : ℕ) (hv : Valid t r a) (hd : -1 ≤ s'-s ∧ s'-s ≤ 1)
    (hy : count e < count e') (hh : ¬ Hit (head s b) (head s' b'))
    (hm : ∀ j, ¬ Hit (main s b e j) (main s' b' e' j)) :
    ∃ i, Hit (aux m a s b e i) (aux m a s' b' e' i) := by
  have ⟨l,u⟩ := ready hv hd (by omega : 1 ≤ count e' - count e)
    (by have := count_range e; have := count_range e'; omega) (head_miss hh) (main_miss hm)
  have hl := hv.low
  obtain ⟨v,hv₀,hv₁,hv₂⟩ := phase (by omega) l u (base a s b e)
  obtain ⟨i,hi,h₁,h₂⟩ := cross e e' hv₀ hv₁
  refine ⟨i,aux_hit m a i h₁ h₂ ?_⟩
  have hZ : num a s b e i = base a s b e + 2*((a:ℤ)-1)*pre e i.val := by
    simp [num,h₁,val]
  have hZ' : num a s' b' e' i = base a s b e + 2*((a:ℤ)-1)*pre e i.val +
      ((a:ℤ)*(s'-s) - (count b' - count b) - 3*(count e' - count e-1)) +
      2*((a:ℤ)-1)*v := by
    rw [num,← hi,h₂,show val true = 1 by rfl]
    unfold base
    ring
  rw [hZ,hZ']
  exact hv₂ (pre e i.val)

theorem equal_step (m : ℕ) (hv : Valid t r a) (s : ℤ) (b : Bits t)
    (he : count e = count e') (hn : e ≠ e') (i : Fin r)
    (hi : pre e' i.val = pre e i.val) (h₁ : e i = false) (h₂ : e' i = true) :
    Hit (aux m a s b e i) (aux m a s b e' i) := by
  have hr := (hv.extra (one_difference e hn he)).1
  have hp : 0 < (a:ℤ)-1 := by omega
  have hz : num a s b e' i = num a s b e i + 3 := by
    unfold num base
    rw [hi,he,h₁,h₂,show val true = 1 by rfl,show val false = 0 by rfl]
    ring
  obtain ⟨hl,hu,hz'⟩ := div_bounds (num a s b e i) hp
  apply aux_hit m a i h₁ h₂
  rw [hz]
  exact div_window hp (by omega) (by omega)

theorem equal_count (m : ℕ) (hv : Valid t r a) (s : ℤ) (b : Bits t)
    (he : count e = count e') (hn : e ≠ e') :
    ∃ i, Hit (aux m a s b e i) (aux m a s b e' i) := by
  obtain ⟨i,hi,hd⟩ := diff e e' hn
  use i
  cases h₁ : e i <;> cases h₂ : e' i
  · exact (hd (h₁.trans h₂.symm)).elim
  · exact equal_step m hv s b he hn i hi h₁ h₂
  · exact (equal_step m hv s b he.symm (Ne.symm hn) i hi.symm h₂ h₁).symm
  · exact (hd (h₁.trans h₂.symm)).elim

theorem separate (m : ℕ) (hv : Valid t r a) (hd : -1 ≤ s'-s ∧ s'-s ≤ 1)
    (hn : s ≠ s' ∨ b ≠ b' ∨ e ≠ e') :
    Hit (head s b) (head s' b') ∨
    (∃ j, Hit (main s b e j) (main s' b' e' j)) ∨
    ∃ i, Hit (aux m a s b e i) (aux m a s' b' e' i) := by
  by_cases hh : Hit (head s b) (head s' b')
  · exact Or.inl hh
  right
  by_cases hm : ∃ j, Hit (main s b e j) (main s' b' e' j)
  · exact Or.inl hm
  right
  push Not at hm
  rcases lt_trichotomy (count e) (count e') with hy|hy|hy
  · exact up m hv hd hy hh hm
  · have h := main_miss hm
    rw [hy,sub_self,add_zero] at h
    have hl := head_miss hh
    have hb := h.window hd.1 hd.2
    unfold Hit at hl
    have hs : s' = s := by omega
    subst s'
    rw [sub_self] at h
    obtain rfl := h.identical
    exact equal_count m hv s b hy (by tauto)
  · obtain ⟨i,hi⟩ := up m hv (by omega) hy (fun h => hh h.symm)
      (fun j h => hm j h.symm)
    exact ⟨i,hi.symm⟩

#print axioms separate
end Bounds609.Box
