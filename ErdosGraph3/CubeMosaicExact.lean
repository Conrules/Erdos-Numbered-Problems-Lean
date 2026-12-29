import ErdosGraph3.CubeMosaicInterval

/-!
# The exact monochromatic minimum throughout a parity interval

The average red degree is constrained to be at least (n+b)/2.
When b = 2ʳ, every dimension of the same parity in [b,b²]
attains the same general bound. This is about the sum of
the counts in the two colors.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Chroma Mosaic

theorem erdos_86_mono_interval {n r k b : ℕ} (p : 0 < k) (hb : b = 2^r*k)
    (l : b ≤ n) (u : n ≤ 4^r*(k+2*(k/2))) (t : n%2 = b%2) :
    ∃ H : Graph n, H ≤ cube n ∧
      4*(H.edgeSet.ncard : ℝ) = 2^n*((n:ℝ)+b) ∧
      8*(mono H : ℝ) = 2^n * ((b:ℝ)^2-n) ∧
      ∀ K : Graph n, K ≤ cube n → (2:ℝ)^n*((n:ℝ)+b) ≤ 4*(K.edgeSet.ncard : ℝ) →
        mono H ≤ mono K := by
  rw [hb] at l t
  obtain ⟨w,s⟩ := Mosaic.interval p l u t
  have h : (b:ℝ) = 2^r*(k:ℝ) := by exact_mod_cast hb
  rw [← h] at s
  obtain ⟨H,e,q,m,_⟩ := s.graph
  refine ⟨H,e,q,m,?_⟩
  intro K a v
  have g := Chroma.lower a v (Nat.cast_nonneg _)
  exact_mod_cast (show (mono H : ℝ) ≤ mono K by linarith only [g,m])

theorem erdos_86_mono_dyadic {n r b : ℕ} (hb : b = 2^r) (l : b ≤ n) (u : n ≤ b^2)
    (t : n%2 = b%2) :
    ∃ H : Graph n, H ≤ cube n ∧
      4*(H.edgeSet.ncard : ℝ) = 2^n*((n:ℝ)+b) ∧
      8*(mono H : ℝ) = 2^n * ((b:ℝ)^2-n) ∧
      ∀ K : Graph n, K ≤ cube n → (2:ℝ)^n*((n:ℝ)+b) ≤ 4*(K.edgeSet.ncard : ℝ) →
        mono H ≤ mono K := by
  have a : b^2 = 4^r := by rw [hb,← pow_mul,mul_comm,pow_mul]; norm_num
  exact erdos_86_mono_interval (r := r) (k := 1) (by decide) (by simpa using hb) l
    (by simpa [a] using u) t

theorem erdos_86_mono_counts {r k d h n : ℕ} (p : 0 < k) (l : 2*d ≤ k) (u : h ≤ 4^r*d)
    (e : n = 4^r*k+2*h) :
    let b := 2^r*(k:ℝ)
    ∃ H : Graph n, H ≤ cube n ∧
      4*(H.edgeSet.ncard : ℝ) = 2^n*(n+b) ∧
      8*(mono H : ℝ) = 2^n*(b^2-n) ∧
      16*(squareCount H : ℝ) = 2^n*(b^2+Mosaic.gap r k d h-n-b) := by
  subst n
  exact (Mosaic.construct p l u).graph

#print axioms erdos_86_mono_interval
#print axioms erdos_86_mono_dyadic
#print axioms erdos_86_mono_counts
end Bounds86
