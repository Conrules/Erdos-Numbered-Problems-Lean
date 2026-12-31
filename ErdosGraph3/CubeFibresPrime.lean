import ErdosGraph3.CubeFibresBand

/-!
# A finite lower bound with a positive correction

Take p ≡ 3 modulo 8 and t nonzero even with t < p.
The order is 2p⁴+tp³. Relative to the main expression
(4+4t/p−(t/p)²)p⁶ for twice the edge count, the selected
band gains exactly t(p−t)p³ before the 2p² loop correction.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {F : Type*} [Field F] {x y u v a b c d z : F}

variable [Fintype F]

lemma levels {m : ℕ} (two : (2:F) ≠ 0) (h : 2*m < Fintype.card F) :
    ∃ T : Finset F, #T = 2*m ∧ 0 ∉ T ∧ ∀ t ∈ T, -t ∈ T := by
  induction m with
  | zero => exact ⟨∅,by simp⟩
  | succ m ih =>
    obtain ⟨T,s,b,c⟩ := ih (by omega)
    have r : #(insert 0 T) < #(univ : Finset F) := by
      rw [card_insert_of_notMem b,card_univ]
      omega
    obtain ⟨x,_,e⟩ := exists_mem_notMem_of_card_lt_card r
    simp only [mem_insert,not_or] at e
    have z : -x ∉ T := fun k => e.2 (neg_neg x ▸ c _ k)
    have q : x ≠ -x := fun u =>
      mul_ne_zero two e.1 (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp u)
    refine ⟨insert x (insert (-x) T),?_,?_,?_⟩
    · rw [card_insert_of_notMem (by simp [q,e.2]),card_insert_of_notMem z]
      omega
    · simp [e.1,Ne.symm e.1,b]
    intro y hy
    simp only [mem_insert] at *
    rcases hy with rfl|rfl|g
    · exact .inr (.inl rfl)
    · exact .inl (neg_neg _)
    exact .inr (.inr (c _ g))

lemma polynomial {q t : ℕ} (sz : q = Fintype.card F) (ne : ¬ IsSquare (-1:F))
    (ns : ¬ IsSquare (2:F)) (two : (2:F) ≠ 0)
    (rep : ∀ t : F, ∃ a b, a^2+b^2 = t)
    (T : Finset F) (tt : #T = t) (p : 0 < t) (z : 0 ∉ T) (g : ∀ x ∈ T, -x ∈ T) :
    4*q^6 + 4*t*q^5 + t*q^4 ≤ 2*extremalNumber (2*q^4+t*q^3) Q3 +
      2*q^2 + t^2*q^3*(q+1) := by
  let k := t*(q+1)-q
  have v : q ≤ t*(q+1) := by nlinarith
  have u (a : band T) : ∑ j : band T, mark incident a.val j.val = k := by
    have h := selected ne rep g a
    rw [← sz,tt] at h
    unfold k
    omega
  have f := lift_lower mirror (thin ns two) (no_loop two z) regular u
  rw [order,band_order,loop_count two,tt,← sz] at f
  have a : k+q = t*(q+1) := Nat.sub_add_cancel v
  have b := congrArg (fun r => t*q^3*r) a
  linarith only [f,b]

theorem construction {p m : ℕ} (hp : p.Prime) (h : p % 8 = 3)
    (pm : 0 < m) (fit : 2*m < p) :
    4*p^6 + 4*(2*m)*p^5 + (2*m)*p^4 ≤ 2*extremalNumber (2*p^4+(2*m)*p^3) Q3 +
      2*p^2 + (2*m)^2*p^3*(p+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ne : ¬ IsSquare (-1:ZMod p) := fun u =>
    (ZMod.exists_sq_eq_neg_one_iff.mp u) (by omega)
  have ns : ¬ IsSquare (2:ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have two : (2:ZMod p) ≠ 0 := by
    intro e
    exact ns ⟨0,by rw [e,zero_mul]⟩
  obtain ⟨T,t,z,c⟩ := levels (m := m) two (by rwa [ZMod.card])
  exact polynomial (ZMod.card p).symm ne ns two (ZMod.sq_add_sq p) T t (by omega) z c

#print axioms levels
#print axioms polynomial
#print axioms construction
end Bounds576
