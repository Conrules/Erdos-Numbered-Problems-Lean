import ErdosGraph3.ConfigSampleThreshold

/-!
# An asymptotic boost in the parameters of Erdős 1157

The power (rs−v)/(s−1) is the Brown–Erdős–Sós exponent.
Whenever it is not an integer, the explicit logarithmic
factor gives a bound stronger than any fixed multiple
of that pure power.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

lemma ex_mono (p : v ≤ k) (q : k ≤ n) (j : 0 < s) :
    ex n r k s ≤ ex n r v s := by
  obtain ⟨H,u,b,t⟩ := attained n r k j q
  rw [← t]
  exact le_ex u (fun _ i w => lt_of_le_of_lt p (b i w))

lemma exponent (x : r ≤ v) (y : 2 ≤ s) :
    ((r:ℝ)*s-v)/(s-1 : ℝ) = (r:ℝ)-(↑(v-r : ℕ):ℝ)/↑(s-1 : ℕ) := by
  have t : (2:ℝ) ≤ s := by exact_mod_cast y
  have z : 0 < (s:ℝ)-1 := by linarith
  rw [Nat.cast_sub x,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  field_simp
  ring

theorem nonintegral (x : r < v) (y : 2 ≤ s) (d : ¬ (s-1) ∣ (v-r)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(((r:ℝ)*s-v)/(s-1 : ℝ))*(Real.log n)^((s-1 : ℝ)⁻¹) ≤
        (ex n r v s:ℝ) := by
  have q := gain (by omega : 0 < s-1) (by omega : 0 < v-r) d r
  rw [Nat.add_sub_of_le x.le,Nat.sub_add_cancel (by omega : 1 ≤ s),
    ← exponent x.le y,Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at q
  exact q

lemma power_tail (x : r < v) (y : 2 ≤ s) (d : ¬ (s-1) ∣ (v-r)) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      M*(n:ℝ)^(((r:ℝ)*s-v)/(s-1 : ℝ)) < (ex n r v s:ℝ) := by
  have q := beats_power (by omega : 0 < s-1) (by omega : 0 < v-r) d r M
  rw [Nat.add_sub_of_le x.le,Nat.sub_add_cancel (by omega : 1 ≤ s),← exponent x.le y] at q
  exact q

#print axioms ex_mono
#print axioms exponent
#print axioms nonintegral
#print axioms power_tail
end Bounds1157.Sample
