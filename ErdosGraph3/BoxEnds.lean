import ErdosGraph3.BoxPrefix

/-!
# The first and last usable auxiliary bits
-/

namespace Bounds609.Box
variable {n : ℕ} (b : Bits n)

theorem pre_false (i : ℕ) : pre (fun _ : Fin n => false) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pre,ih]
    split <;> rfl

theorem pre_true (i : ℕ) (hi : i ≤ n) : pre (fun _ : Fin n => true) i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pre,ih (by omega),dif_pos (show i < n by omega)]
    simp [val]

theorem first_one (h : 0 < count b) :
    ∃ i : Fin n, pre b i.val = 0 ∧ b i = true := by
  let o : Bits n := fun _ => false
  have hc : count o = 0 := pre_false _
  obtain ⟨i,hi,_,hx⟩ := cross o b (v := 0) le_rfl (by omega)
  rw [show pre o i.val = 0 from pre_false _,sub_zero] at hi
  exact ⟨i,hi,hx⟩

theorem first_zero (h : count b < n) :
    ∃ i : Fin n, pre b i.val = i.val ∧ b i = false := by
  let o : Bits n := fun _ => true
  have hc : count o = n := pre_true _ le_rfl
  obtain ⟨i,hi,hx,_⟩ := cross b o (v := 0) le_rfl (by omega)
  rw [show pre o i.val = i.val from pre_true _ i.isLt.le] at hi
  exact ⟨i,by omega,hx⟩

theorem last_zero (h : count b < n) :
    ∃ i : Fin n, count b - pre b i.val = (n:ℤ) - 1 - i.val ∧ b i = false := by
  let o : Bits n := fun _ => true
  have hc : count o = n := pre_true _ le_rfl
  obtain ⟨i,hi,hx,_⟩ := cross b o (v := (n:ℤ)-count b-1) (by omega) (by omega)
  rw [show pre o i.val = i.val from pre_true _ i.isLt.le] at hi
  exact ⟨i,by omega,hx⟩

theorem count_of_zero_bit (i : Fin n) (h : b i = false) : count b < n := by
  have ha := pre_suffix b i
  have hb := pre_range b i.val
  rw [h,show val false = 0 by rfl] at ha
  omega

theorem one_difference {c : Bits n} (hn : b ≠ c) (he : count b = count c) :
    2 ≤ n := by
  obtain ⟨i,_,h⟩ := diff b c hn
  have hb := pre_suffix b i
  have hc := pre_suffix c i
  by_contra! hlt
  have h0 : i.val = 0 := by omega
  rw [h0,pre_zero] at hb hc
  have ht : val (b i) ≠ val (c i) := by
    cases x : b i <;> cases y : c i <;> simp [x,y,val] at h ⊢
  omega

#print axioms last_zero
end Bounds609.Box
