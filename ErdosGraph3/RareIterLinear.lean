import ErdosGraph3.RareIterGeneral

/-!
# The 11/15 and 4/15 logarithmic exponents for H₅

For an m-edge target with no isolates and degeneracy at most d,
the condition d¹⁵ ≤ m⁶(log m)¹¹(log(1+log m))⁴ now gives
R(H₅,H) ≤ 2⁴³m. The second theorem enlarges
the admissible range when the exceptional subgraph has
small degeneracy.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d e : ℕ}
  {X r p L q β u γ : ℝ}

lemma iter_lift {m : ℕ} (mp : 0 < m) (o : 2^43*m ≤ N)
    (lim : p ≤ (m:ℝ)^6*(log m)^11*(gain m)^4) :
    (2:ℝ)^256*p ≤ (N:ℝ)^6*(log N)^11*(gain N)^4 := by
  have a : (1:ℝ) ≤ m := by exact_mod_cast mp
  have u : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
  have x : (2:ℝ)^43*m ≤ N := by exact_mod_cast o
  have l := log_nonneg a
  have z := zero_le_one.trans a
  have k := mul_nonneg (mul_nonneg (pow_nonneg z 6) (pow_nonneg l 11))
    (pow_nonneg (gain_nonneg a) 4)
  calc
    _ ≤ 2^256*((m:ℝ)^6*(log m)^11*(gain m)^4) :=
      mul_le_mul_of_nonneg_left lim (pow_nonneg (by norm_num) _)
    _ ≤ 2^(43*6)*((m:ℝ)^6*(log m)^11*(gain m)^4) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 256 ≤ 43*6)) k
    _ = ((2:ℝ)^43*m)^6*(log m)^11*(gain m)^4 := by
      rw [mul_pow,← pow_mul]
      simp only [mul_assoc]
    _ ≤ _ := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) x 6)
      (pow_le_pow_left₀ l (log_le_log (one_pos.trans_le a) u) 11)
      (pow_nonneg l 11) (by positivity))
      (pow_le_pow_left₀ (gain_nonneg a) (gain_mono a u) 4) (by positivity)
      (mul_nonneg (by positivity) (pow_nonneg (log_nonneg (a.trans u)) 11))

variable [Fintype V] [Fintype W] {m : ℕ}

theorem erdos_567_h5_iter_linear (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (count : #H.edgeFinset = m) (mp : 0 < m)
    (active : ∀ x, ∃ y, H.Adj x y) (low : Degenerate H univ d)
    (lim : (d:ℝ)^15 ≤ (m:ℝ)^6*(log m)^11*(log (1+log m))^4)
    (order : 2^43*m ≤ Fintype.card V) : H5 ⊑ G ∨ H ⊑ Gᶜ :=
  erdos_567_h5_iter_general G H rfl (by omega) active (by omega) low (iter_lift mp order lim)

theorem erdos_567_h5_iter_dual (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (count : #H.edgeFinset = m) (mp : 0 < m)
    (active : ∀ x, ∃ y, H.Adj x y) (low : Degenerate H univ d)
    (tiny : Degenerate H (exceptional H univ (√((2:ℝ)^50*m))) e)
    (cap : (d:ℝ)^5 ≤ (m:ℝ)^2*(log m)^5)
    (mix : (d:ℝ)^10*(e:ℝ)^5 ≤ (m:ℝ)^6*(log m)^11*(log (1+log m))^4)
    (order : 2^50*m ≤ Fintype.card V) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  have l := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast mp)
  obtain ⟨a,_⟩ := dual_lift mp order cap (e := 0) (by
    rw [Nat.cast_zero,zero_pow (by decide : 5 ≠ 0),mul_zero]; positivity)
  have b := iter_lift mp (by omega : 2^43*m ≤ Fintype.card V) mix
  rw [← mul_assoc] at b
  refine erdos_567_h5_iter_mixed G H rfl (by omega) active (by omega) low (tiny.restrict ?_) a b
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u,lt_of_le_of_lt (sqrt_le_sqrt (by exact_mod_cast order)) v⟩

#print axioms iter_lift
#print axioms erdos_567_h5_iter_linear
#print axioms erdos_567_h5_iter_dual
end Bounds567.Packing.Rare
