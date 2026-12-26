import ErdosGraph3.BipartiteBorder

/-!
# The nonsquare case near the diagonal t = k

Write s = t(k-1)+1. If s is a nonsquare and the low
valency r = t-b satisfies r(r-4) <= s-1, then the rank
obstruction applies. The inequality follows for all
2 <= t <= k+3. This includes t=k, k+2 and k+3.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

def lows (H : Finset V) : Finset (Option V) := Hᶜ.image some

theorem Frame.low_rim (h : Frame G m t b H) :
    Trace.Rim (border G m t b) (residue G m t)
      (Trace.cut (lows H) (border G m t b)) (Trace.cut (lows H) (Trace.J _))
      (#(lows H) : ℚ) ((t-b:ℕ) : ℚ) := by
  apply h.regular.restrict
  · rintro (_|i) n (_|j) <;> try rfl
    have a : i ∈ H := by simpa [lows] using n
    simp [residue,h.saturated a,h.drop_eq,a]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [border]
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    by_cases a : G.Adj i j <;> simp [border,adjMatrix_apply,a]
  · intro x hx
    obtain ⟨i,u,rfl⟩ := mem_image.mp hx
    have v := mem_compl.mp u
    have k : hit G Hᶜ i = t-b := by
      have r := h.equitable i
      rw [h.drop_eq,if_neg v,mul_one] at r
      omega
    have f : Hᶜ.filter (G.Adj i) = G.neighborFinset i ∩ Hᶜ := by ext; simp [and_comm]
    rw [lows,sum_image (Function.Injective.injOn (show Function.Injective (@some V) from
      fun _ _ e => Option.some.inj e))]
    simp only [border,Matrix.of_apply,adjMatrix_apply,← sum_filter,f,sum_const,nsmul_eq_mul,mul_one]
    exact congrArg Nat.cast k

theorem Frame.count_low (h : Frame G m t b H) :
    #(lows H) + b = top m t := by
  rw [lows,card_image_of_injective _ (show Function.Injective (@some V) from
    fun _ _ e => Option.some.inj e)]
  exact h.card_low

theorem Frame.rank_test (h : Frame G m t b H) (irr : ¬ IsSquare (t*m+1))
    (near : (t-b)^2 ≤ t*m + 4*(t-b)) : False := by
  have w := h.count_low
  have bt : b ≤ t := h.extra.trans h.pos
  have c : #(lows H) = t*m+1+(t-b) := by unfold top at w; omega
  apply h.regular.exclude h.low_rim _ _ (Nat.succ_pos _) irr
  · rw [c]
    let u := ((t-b:ℕ):ℚ)
    let s := ((t*m+1:ℕ):ℚ)
    have a : u^2 ≤ (s-1)+4*u := by
      have z : u^2 ≤ ((t*m:ℕ):ℚ)+4*u := by unfold u; exact_mod_cast near
      simpa only [s,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using z
    have p : 1 < s := by
      unfold s
      exact_mod_cast (show 1 < t*m+1 by have := h.spread; omega)
    rw [Nat.cast_add (t*m+1) (t-b)]
    change s*(u-1)^2 < (s+u)^2
    by_cases zero : u = 0
    · rw [zero]
      nlinarith
    have v := mul_le_mul_of_nonneg_left a (show 0 ≤ s by linarith)
    linarith only [v,sq_pos_of_ne_zero zero]
  · rw [border_trace,add_comm,← Nat.cast_add,w]
  · exact_mod_cast c

theorem Dense.near (h : Dense G m t) (irr : ¬ IsSquare (t*m+1))
    (range : t ≤ m+4) : False := by
  obtain ⟨H,b,w⟩ := h.frame
  apply w.rank_test irr
  by_cases small : t-b ≤ 4
  · nlinarith
  have r : t-b ≤ t := Nat.sub_le _ _
  have f : (t-b)^2 ≤ (t-b)*(m+4) := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (r.trans range)
  nlinarith

#print axioms Frame.rank_test
#print axioms Dense.near
end Bounds558.Extremal
