import ErdosGraph3.BoxLabels

/-!
# Range and endpoint conditions of the expansion

On the left choose the first one of the auxiliary block if
present. On the right choose its last zero. Their different
roles account for the varying lengths of auxiliary coordinates.
-/

namespace Bounds609.Box
variable {t r a m : ℕ}

def Inside (m : ℕ) (s : ℤ) := 1 ≤ s ∧ s ≤ 2*(m:ℤ)
def End (m : ℕ) (s : ℤ) := s = 1 ∨ s = 2*(m:ℤ)

theorem head_range {s : ℤ} (hs : Inside m s) (b : Bits t) :
    Inside (m+t) (head s b) := by
  have := count_range b
  unfold head Inside at *
  omega

theorem main_range {s : ℤ} (hs : Inside m s) (b : Bits t) (e : Bits r) (j : Fin t) :
    Inside (2*m+2*j.val+r) (main s b e j) := by
  have := count_range e
  have := pre_range b j.val
  have := val_range (b j)
  unfold main Inside at *
  omega

theorem left (m : ℕ) (hv : Valid t r a) (b : Bits t) (e : Bits r) :
    head 1 b = 1 ∨ (∃ j, main 1 b e j = 1) ∨ (∃ i, aux m a 1 b e i = 1) := by
  have hb := count_range b
  by_cases h : count b = 0
  · left
    unfold head
    omega
  right
  have he := count_range e
  by_cases h' : count e = 0
  · obtain ⟨j,hj,hv⟩ := first_one b (by omega)
    exact Or.inl ⟨j,by simp [main,hj,h',hv,val]⟩
  obtain ⟨i,hi,hbit⟩ := first_one e (by omega)
  refine Or.inr ⟨i,?_⟩
  have hp : 0 < (a:ℤ)-1 := by have := hv.low; omega
  have hu : num a 1 b e i < 2*((a:ℤ)-1) := by
    unfold num base
    rw [hi,mul_zero,mul_one,hbit,show val true = 1 by rfl]
    omega
  have hl : num a 1 b e i / ((a:ℤ)-1) < 2 := by
    have hd := div_bounds (num a 1 b e i) hp
    by_contra! hn
    linarith [hd.1,hd.2.2,mul_le_mul_of_nonneg_left hn hp.le]
  unfold aux clamp
  rw [hbit,show val true = 1 by rfl]
  omega

theorem right (m : ℕ) (hv : Valid t r a) (b : Bits t) (e : Bits r) :
    head (2*m) b = 2*((m+t:ℕ):ℤ) ∨
    (∃ j, main (2*m) b e j = 2*((2*m+2*j.val+r:ℕ):ℤ)) ∨
    ∃ i, aux m a (2*m) b e i = 2*(cap m t a i:ℤ) := by
  have hb := count_range b
  by_cases h : count b = t
  · left
    unfold head
    omega
  right
  have he := count_range e
  by_cases h' : count e = r
  · obtain ⟨j,hj,hv⟩ := first_zero b (by omega)
    exact Or.inl ⟨j,by unfold main; rw [hj,h',hv,show val false = 0 by rfl]; omega⟩
  obtain ⟨i,hi,hbit⟩ := last_zero e (by omega)
  refine Or.inr ⟨i,?_⟩
  have hp : 0 < (a:ℤ)-1 := by have := hv.low; omega
  have hu : top m t a i ≤ num a (2*m) b e i := by
    unfold num base top
    rw [hbit,show val false = 0 by rfl]
    have h1 : 0 ≤ (2*((a:ℤ)-1)-3) * pre e i.val := by
      by_cases hr : 2 ≤ r
      · have := (hv.extra hr).1
        exact mul_nonneg (by omega) (pre_range e i.val).1
      rw [show i.val = 0 by omega,pre_zero,mul_zero]
    have h2 : count b < t := by omega
    linarith
  have hl : top m t a i / ((a:ℤ)-1) ≤ num a (2*m) b e i / ((a:ℤ)-1) := by
    exact Int.ediv_le_ediv hp hu
  unfold aux clamp
  rw [hbit,show val false = 0 by rfl,cap_cast]
  omega

#print axioms left
#print axioms right
end Bounds609.Box
