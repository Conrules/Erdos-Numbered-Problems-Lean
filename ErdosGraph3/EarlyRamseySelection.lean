import ErdosGraph3.EarlyRamseyPrice

/-!
# A weighted Erdős–Rado selection with forbidden sets

Construct a list in increasing order. Every earlier pair has
a fixed triple colour to all later vertices. Every vertex has
a fixed pair label to all later vertices. The weighted risk
of forbidden sets grows by a bounded factor at every step.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

variable [LinearOrder V]

variable {𝓑 : Finset (Finset V)}

def payment (b : ℝ) (m i : ℕ) := exp (b*(m+1:ℝ)*i)

theorem selection (w : Rich μ Γ r) (g : #Γ ≤ q)
    (c : Finset V → Bool) (h : ∀ Z ∈ 𝓑, #Z ≤ a)
    (l : price q a m * m ≤ r) (e : i ≤ m) :
    ∃ S T : Finset V, #S = i ∧ Rado.Stable 2 c S T ∧ Labelled Γ S T ∧
      exp (-price q a m * i) ≤ mass μ T ∧
      risk μ 𝓑 S ≤ payment (price q a m) m i * risk μ 𝓑 ∅ := by
  let b := price q a m
  have h₀ : 0 ≤ b := (price_pos _ _ _).le
  induction i with
  | zero =>
    refine ⟨∅,univ,rfl,⟨by simp,?_⟩,by simp [Labelled],by simp [mass_univ],by simp [payment]⟩
    intro E j v
    simp [subset_empty.mp j] at v
  | succ i ih =>
    obtain ⟨S,T,k,f,j,o,t⟩ := ih (by omega)
    have e₀ : i ≤ m := by omega
    have a₀ : exp (-r) ≤ mass μ T := by
      refine le_trans (exp_le_exp.mpr ?_) o
      rw [neg_mul,neg_le_neg_iff]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e₀) h₀).trans l
    obtain ⟨B,v,n₀,z⟩ := candidates w ((exp_pos _).trans_le o) a₀
    obtain ⟨x,y,d⟩ := pick μ S h ((div_pos ((exp_pos _).trans_le o) (by norm_num)).trans_le n₀)
    obtain ⟨E,ep,U,s,u,m₀,p⟩ := choose_label μ x S c
      ((div_pos ((exp_pos _).trans_le o) (by norm_num)).trans_le (z x y))
      (fun _ a => (mem_filter.mp (mem_inter.mp a).1).2.2)
    have v₀ : U ⊆ T := s.trans inter_subset_right
    refine ⟨insert x S,U,by rw [card_insert_of_notMem (f.fresh (v y)),k],
      f.advance (v y) (fun _ a => (mem_filter.mp (mem_inter.mp (s a)).1).2.1) v₀ p,
      j.advance f (v y) v₀ ep m₀,?_,?_⟩
    · rw [Nat.cast_succ]
      apply keep_tail o (z x y) u _ (mass_nonneg _ _)
      rw [k,←mul_assoc]
      refine le_trans ?_ (tail_cost q a m)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) e₀) (by positivity) (by positivity)
    have t₀ := keep_risk h₀ e₀ o n₀ d (risk_cost q a m) (risk_nonneg _ _ _) (risk_nonneg _ _ _)
    refine t₀.trans ((mul_le_mul_of_nonneg_left t (exp_pos _).le).trans ?_)
    have q₀ : payment b m (i+1) = exp (b*(m+1:ℝ))*payment b m i := by
      rw [payment,payment,←exp_add,Nat.cast_succ]
      congr 1
      ring
    rw [q₀,mul_assoc]

#print axioms selection
end Bounds562.Early
