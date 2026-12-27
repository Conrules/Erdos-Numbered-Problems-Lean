import ErdosGraph3.TwelveCompat

/-!
# Exact one-sided compatibility

For a permutation π added as a thirteenth row, absence of a
rainbow subarray with four rows and three columns involving π
characterizes the twelve original rows. We verify the reverse
implication by normalizing two column indices. The obstruction
for the original square is due to Lopez.
-/

namespace Bounds811.Twelve

private def apart (c i j : I) :=
  decide (∀ x y : J, L i (![11,0,c] x) ≠ L j (![11,0,c] y))

set_option maxHeartbeats 3000000 in
private theorem not_four (c : I) (hc : c ≠ 0) (he : c ≠ 11) :
    ∀ i j : I, apart c i j → ∀ k : I, apart c i k → apart c j k →
      ∀ l : I, apart c i l → apart c j l → apart c k l → False := by
  fin_cases c <;> first | contradiction | decide +kernel

private theorem aligned {a : I} {u v : J → I}
    (h : Full (L a ∘ v) u v) (hx : v 0 = 11) (hy : v 1 = 0) : False := by
  let c := v 2
  have hc : c ≠ 0 := fun e => (by decide : (2:J) ≠ 1) (h.cols (e.trans hy.symm))
  have he : c ≠ 11 := fun e => (by decide : (2:J) ≠ 0) (h.cols (e.trans hx.symm))
  have hv : v = ![11,0,c] := by
    funext j
    fin_cases j
    · exact hx
    · exact hy
    · rfl
  let r := join a u
  have H (i : R) (j : J) :
      board (L a ∘ v) u v (i,j) = L (r i) (![11,0,c] j) := by
    rw [← hv]
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp [r]
  have h₁ (i j : R) (ne : i ≠ j) : apart c (r i) (r j) := by
    apply decide_eq_true
    intro x y ha
    rw [← H,← H] at ha
    exact ne (congrArg Prod.fst (h ha))
  exact not_four c hc he (r 0) (r 1) (h₁ 0 1 (by decide))
    (r 2) (h₁ 0 2 (by decide)) (h₁ 1 2 (by decide))
    (r 3) (h₁ 0 3 (by decide)) (h₁ 1 3 (by decide)) (h₁ 2 3 (by decide))

theorem original (a : I) : ¬ Found (L a) := by
  rintro ⟨u,v,h⟩
  have ne : v 0 ≠ v 1 := h.cols.ne (by decide)
  obtain ⟨A,ha,hb,_⟩ := Change.normalize (c := 11) ne
    (Ne.symm ((diag_iff _ _).not.mpr ne))
  have hh := h.map A
  rw [show A.t ∘ (L a ∘ v) = L (A.p a) ∘ (A.p ∘ v) by
    funext j; simp [A.law]] at hh
  exact aligned hh ha hb

theorem exact_rows {π : I → I} (hp : Function.Injective π) :
    ¬ Found π ↔ ∃ i, π = L i := by
  refine ⟨compatible hp,?_⟩
  rintro ⟨i,rfl⟩
  exact original i

#print axioms exact_rows
end Bounds811.Twelve
