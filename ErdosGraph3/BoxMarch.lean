import ErdosGraph3.BoxPrefix

/-!
# Separation by the first block of an expansion

If no output in the first block separates the two rows, a
difference of prefix counts cannot cross a certain barrier.
This works even when the auxiliary counts differ by more than one.
-/

namespace Bounds609.Box
variable {t : ℕ} {b c : Bits t}

def Hit (x y : ℤ) := x + 1 = y ∨ y + 1 = x

theorem Hit.symm {x y : ℤ} (h : Hit x y) : Hit y x := Or.symm h

def Quiet (b c : Bits t) (h : ℤ) : Prop :=
  ∀ i : Fin t, ¬ Hit 0 (2 * (h + 2 * (pre c i.val - pre b i.val)) - (val (c i) - val (b i)))

theorem Quiet.symm {h : ℤ} (q : Quiet b c h) : Quiet c b (-h) := by
  intro i
  have hi := q i
  unfold Hit at hi ⊢
  omega

theorem Quiet.barrier {h : ℤ} (q : Quiet b c h) (hh : -1 ≤ h) :
    -1 ≤ h + 2 * (count c - count b) := by
  have hstep (k : ℕ) (hk : k ≤ t) : -1 ≤ h + 2 * (pre c k - pre b k) := by
    induction k with
    | zero => simpa using hh
    | succ k ih =>
      let i : Fin t := ⟨k,hk⟩
      have hi := q i
      unfold Hit at hi
      have hb := val_range (b i)
      have hc := val_range (c i)
      have hprev : -1 ≤ h + 2 * (pre c i.val - pre b i.val) := ih (by omega)
      rw [step c i,step b i]
      omega
  exact hstep t le_rfl

theorem Quiet.window {h : ℤ} (q : Quiet b c h) (hh : -1 ≤ h) (hu : h ≤ 1) :
    -1 ≤ h + 2 * (count c - count b) ∧ h + 2 * (count c - count b) ≤ 1 := by
  have hi := q.symm.barrier (by omega)
  exact ⟨q.barrier hh,by omega⟩

theorem Quiet.identical (q : Quiet b c 0) : b = c := by
  by_contra hn
  obtain ⟨i,hp,hi⟩ := diff b c hn
  have h := q i
  unfold Hit at h
  rw [hp] at h
  cases x : b i <;> cases y : c i <;> simp [x,y,val] at hi h

#print axioms Quiet.barrier
end Bounds609.Box
