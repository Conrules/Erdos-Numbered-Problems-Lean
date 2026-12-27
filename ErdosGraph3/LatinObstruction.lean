import ErdosGraph3.LatinExtend
import ErdosGraph3.LatinCases
import ErdosGraph3.LatinBlocks

/-!
# Consequences of excluding an alternating selection of four columns

For every pair of rows the relative permutation has a three-cycle.
One selected pair can be brought to the explicit starting rows.
-/

namespace Bounds811.Latin
variable {a : Row} {p : Perm}

def Alternates (p : Perm) : Prop :=
  ∃ u : Perm, ∀ i : Fin 4, (rename u p (evenPos i)).val = 2*i.val + 1

def Exceptional (a : Row) := a = short ∨ a = long

private theorem digits (h : Exceptional a) :
    ∀ i j : I, read a i = j.val → digit a.1 i = j.val + 1 ∧ digit a.2 j = i.val + 1 := by
  rcases h with rfl | rfl <;> decide +kernel

theorem Shows.records (m : Shows a p) (h : Exceptional a) : Records a p := by
  intro i
  simp only [i.isLt,if_true]
  exact digits h i (p i) (m i)

theorem Shows.third (m : Shows a p) (h : Exceptional a) : Third p := by
  have check : read a 0 = 1 ∧ read a 1 = 2 ∧ read a 2 = 0 := by
    rcases h with rfl | rfl <;> decide +kernel
  have e : p 0 = 1 := Fin.ext ((m 0).symm.trans check.1)
  have f : p 1 = 2 := Fin.ext ((m 1).symm.trans check.2.1)
  have g : p 2 = 0 := Fin.ext ((m 2).symm.trans check.2.2)
  exact ⟨0,by rw [e,f,g]⟩

theorem exceptional (der : ∀ i, p i ≠ i) (no : ¬ Alternates p) :
    ∃ u : Perm, ∃ a : Row, Exceptional a ∧ Shows a (rename u p) := by
  obtain ⟨u,m|m|m⟩ := split_cases p der
  · exact (no ⟨u,m⟩).elim
  · exact ⟨u,short,Or.inl rfl,m⟩
  · exact ⟨u,long,Or.inr rfl,m⟩

theorem Third.rename_by (u : Perm) (h : Third p) : Third (rename u p) := by
  obtain ⟨i,e⟩ := h
  exact ⟨u i,by simp [rename_apply,e]⟩

theorem Third.pull {u : Perm} (h : Third (rename u p)) : Third p := by
  obtain ⟨i,e⟩ := h
  use u.symm i
  simpa [rename_apply] using congrArg u.symm e

theorem base_records : Records base (Equiv.refl I) := by
  unfold Records Prefix
  decide +kernel

theorem seed_mem {s : List Row} (cover : Covers a s) {P : I → Perm} (sep : Separated P) (cy : Cyclic P)
    (r : P 0 = Equiv.refl I) (ha : Records a (P 1))
    (i : I) (hi : 2 ≤ i.val) : ∃ b ∈ s, Records b (P i) := by
  have s : (0:I) ≠ i := Fin.ne_of_val_ne (show 0 ≠ i.val by omega)
  have t : (1:I) ≠ i := Fin.ne_of_val_ne (show 1 ≠ i.val by omega)
  suffices ∃ b ∈ localPool a (P i 0) (P i 1), Records b (P i) by
    obtain ⟨b,mb,hb⟩ := this
    exact ⟨b,cover.mem mb,hb⟩
  refine complete (P i) ?_ ?_
  · intro x
    have v := (sep 0 i s x).symm
    rw [r,Equiv.refl_apply] at v
    have front : (if x.val == 0 then (P i x).val == (P i 0).val
        else if x.val == 1 then (P i x).val == (P i 1).val else true) = true := by
      split
      · rename_i e
        have : x = 0 := Fin.ext (beq_iff_eq.mp e)
        subst x
        simp
      split
      · rename_i e
        have : x = 1 := Fin.ext (beq_iff_eq.mp e)
        subst x
        simp
      · rfl
    simp only [startAt,front]
    simp [ha.fwd,Fin.val_inj,v,(sep 1 i t x).symm]
  · intro b hb
    have h0 : Records base (P 0) := by rw [r]; exact base_records
    rw [Bool.and_eq_true]
    exact ⟨triangle_eq h0 hb (cy 0 i s),triangle_eq ha hb (cy 1 i t)⟩

#print axioms seed_mem
end Bounds811.Latin
