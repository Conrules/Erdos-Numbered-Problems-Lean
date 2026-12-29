import ErdosGraph3.SevenAsymWindows

/-!
# A common lower coefficient for several ranges of the fixed minimum

The order threshold for the second assertion is uniform in
k and the edge count. The nine-edge case on seven vertices uses
the second field in addition to the sparse host.
-/

noncomputable section
namespace Bounds766.Leading
open Finset SimpleGraph Real Bounds766.Seven Bounds766.FieldGraph
open Filter
open scoped ENat Topology
open scoped Classical

variable {n p q k l : ℕ} {a b c : ℝ}

lemma count_real (hq : 0 < q) : (count q:ℝ) = 2*(q:ℝ)^3-(q:ℝ)^2 := by
  unfold count
  rw [Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring

lemma count_large (ha : 0 < a) (hq : q.Prime)
    (l : a * √(n:ℝ) < q) (f : 2*q^2 ≤ n)
    (room : 1 ≤ (2*a^3-c) * √(n:ℝ)) :
    c*n * √(n:ℝ) ≤ count q := by
  have e : 2*(q:ℝ)^2 ≤ n := by exact_mod_cast f
  have s := pow_le_pow_left₀ (by positivity) l.le 3
  rw [mul_pow,show (3:ℕ) = 2+1 by decide,pow_succ (√(n:ℝ)),sq_sqrt
    (Nat.cast_nonneg (α := ℝ) n),show (2:ℕ)+1 = 3 by decide] at s
  rw [count_real hq.pos]
  linarith only [s,e,mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

theorem lower_package (h : c < coeff) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, c*n * √(n:ℝ) ≤ m ∧ (m:ℕ∞) ≤ minExtremalNumber n 7 9 ∧
      (∀ k l : ℕ, 5 ≤ k → (k-1)^2/4 + 1 < l → (m:ℕ∞) ≤ minExtremalNumber n k l) := by
  obtain ⟨a,u,v,g⟩ := choose_lower h
  have t : Tendsto (fun n : ℕ => (2*a^3-c)*√(n:ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  filter_upwards [windows u v,t.eventually (eventually_ge_atTop 1)] with n f room
  obtain ⟨p,q,hp,hq,s,m,l⟩ := f
  have y : 2*q^2 ≤ n := by
    rw [sq,← mul_assoc]
    exact (Nat.mul_le_mul_right _ s.le).trans m
  exact ⟨count q,count_large u hq l y room,pair_count hp hq s m⟩

lemma to_real {m : ℕ} (fit : l ≤ k.choose 2)
    (h : (m:ℕ∞) ≤ minExtremalNumber n k l) : (m:ℝ) ≤ (minExtremalNumber n k l).toNat := by
  obtain ⟨G,_,t⟩ := minimum n fit
  rw [← t,ENat.toNat_natCast]
  exact_mod_cast (show m ≤ extremalNumber n G by exact_mod_cast h.trans t.ge)

theorem nine_lower (h : c < coeff) :
    ∀ᶠ n : ℕ in atTop, c*n * √(n:ℝ) ≤ (minExtremalNumber n 7 9).toNat := by
  filter_upwards [lower_package h] with n g
  obtain ⟨m,l,w,_⟩ := g
  exact l.trans (to_real (by decide) w)

theorem lower_fixed (h : c < coeff) :
    ∀ᶠ n : ℕ in atTop, ∀ k l : ℕ, 5 ≤ k → (k-1)^2/4 + 1 < l → l ≤ k.choose 2 →
      c*n * √(n:ℝ) ≤ (minExtremalNumber n k l).toNat := by
  filter_upwards [lower_package h] with n g
  obtain ⟨m,l,_,w⟩ := g
  exact fun k j u v s => l.trans (to_real s (w k j u v))

#print axioms count_large
#print axioms nine_lower
#print axioms lower_fixed
end Bounds766.Leading
