import ErdosGraph3.RareDualTarget

/-!
# A linear Ramsey number with two linked logarithmic exponents

Write d for a degeneracy bound and e for a degeneracy bound
on the subgraph induced by vertices of degree above 2²⁵√m.
Here m counts the edges of the target. We obtain a linear bound
if d⁵ ≤ m²(log m)⁵ and d¹⁰ e⁵ ≤ m⁶(log m)¹¹.
In particular the full log m factor is available for d when
e⁵ ≤ m² log m. The general H₅ question is still open.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d e : ℕ}
  {X r p L q β u γ : ℝ}

variable {m : ℕ} [Fintype V] [Fintype W]

lemma dual_lift (mp : 0 < m) (o : 2^50*m ≤ N)
    (cap : (d:ℝ)^5 ≤ (m:ℝ)^2*(log m)^5)
    (mix : (d:ℝ)^10*(e:ℝ)^5 ≤ (m:ℝ)^6*(log m)^11) :
    (2:ℝ)^100*(d:ℝ)^5 ≤ (N:ℝ)^2*(log N)^5 ∧
    (2:ℝ)^240*(d:ℝ)^10*(e:ℝ)^5 ≤ (N:ℝ)^6*(log N)^11 := by
  have a : (1:ℝ) ≤ m := by exact_mod_cast mp
  have u : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
  have x : (2:ℝ)^50*m ≤ N := by exact_mod_cast o
  have y : (2:ℝ)^40*m ≤ N := le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 40 ≤ 50))
      (Nat.cast_nonneg m)) x
  have b := log_nonneg a
  have c := log_le_log (one_pos.trans_le a) u
  constructor
  · calc
      _ ≤ (2:ℝ)^100*((m:ℝ)^2*(log m)^5) := mul_le_mul_of_nonneg_left cap (by positivity)
      _ = ((2:ℝ)^50*m)^2*(log m)^5 := by rw [mul_pow,← pow_mul,mul_assoc]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) x 2)
        (pow_le_pow_left₀ b c 5) (pow_nonneg b 5) (sq_nonneg _)
  calc
    _ = (2:ℝ)^240*((d:ℝ)^10*(e:ℝ)^5) := mul_assoc _ _ _
    _ ≤ (2:ℝ)^240*((m:ℝ)^6*(log m)^11) :=
      mul_le_mul_of_nonneg_left mix (pow_nonneg (by norm_num) _)
    _ = ((2:ℝ)^40*m)^6*(log m)^11 := by rw [mul_pow,← pow_mul,mul_assoc]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) y 6)
      (pow_le_pow_left₀ b c 11) (pow_nonneg b 11) (by positivity)

theorem erdos_567_h5_dual (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (count : #H.edgeFinset = m) (mp : 0 < m)
    (active : ∀ x, ∃ y, H.Adj x y) (low : Degenerate H univ d)
    (tiny : Degenerate H (exceptional H univ (√((2:ℝ)^50*m))) e)
    (cap : (d:ℝ)^5 ≤ (m:ℝ)^2*(log m)^5)
    (mix : (d:ℝ)^10*(e:ℝ)^5 ≤ (m:ℝ)^6*(log m)^11)
    (order : 2^50*m ≤ Fintype.card V) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  obtain ⟨a,b⟩ := dual_lift mp order cap mix
  refine erdos_567_h5_mixed G H rfl (by omega) active (by omega) low (tiny.restrict ?_) a b
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u,lt_of_le_of_lt (sqrt_le_sqrt (by exact_mod_cast order)) v⟩

theorem erdos_567_h5_full_log (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (count : #H.edgeFinset = m) (mp : 0 < m)
    (active : ∀ x, ∃ y, H.Adj x y) (low : Degenerate H univ d)
    (tiny : Degenerate H (exceptional H univ (√((2:ℝ)^50*m))) e)
    (cap : (d:ℝ)^5 ≤ (m:ℝ)^2*(log m)^5)
    (small : (e:ℝ)^5 ≤ (m:ℝ)^2*log m)
    (order : 2^50*m ≤ Fintype.card V) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  refine erdos_567_h5_dual G H count mp active low tiny cap ?_ order
  calc
    _ = ((d:ℝ)^5)^2*(e:ℝ)^5 := by ring
    _ ≤ ((m:ℝ)^2*(log m)^5)^2 * ((m:ℝ)^2*log m) := mul_le_mul
      (pow_le_pow_left₀ (by positivity) cap 2) small (by positivity) (sq_nonneg _)
    _ = _ := by ring

#print axioms dual_lift
#print axioms erdos_567_h5_dual
#print axioms erdos_567_h5_full_log
end Bounds567.Packing.Rare
