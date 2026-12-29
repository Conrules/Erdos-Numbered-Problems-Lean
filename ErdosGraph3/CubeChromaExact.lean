import ErdosGraph3.CubeChromaGraphs

/-!
# Sharp finite bounds for monochromatic squares

Color a subgraph of the cube red and its relative complement
blue. If the average red degree is at least (n+b)/2 for b ≥ 0,
there are at least 2ⁿ(b²−n)/8 monochromatic squares. For
n = 4ʳm and b = 2ʳ(m−2d) with 0 ≤ 4d ≤ m this minimum is exact.
Both colors are included in the objective here.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Chroma

theorem erdos_86_mono_bound {n : ℕ} {H : Graph n} (h : H ≤ cube n) {b : ℝ}
    (z : 0 ≤ b) (e : (2:ℝ)^n*(n+b) ≤ 4*(H.edgeSet.ncard : ℝ)) :
    2^n * (b^2 - n) ≤ 8*(squareCount H + (squareCount (cube n \ H) : ℝ)) := by
  simpa only [mono,Nat.cast_add] using Chroma.lower h e z

theorem erdos_86_mono_exact {m n d r : ℕ} (hm : 4*d ≤ m) (hn : n = 4^r*m)
    {b : ℝ} (hb : b = 2^r*(m-2*(d:ℝ))) :
    ∃ H : Graph n, H ≤ cube n ∧
      4*(H.edgeSet.ncard : ℝ) = 2^n*(n+b) ∧
      8*(mono H : ℝ) = 2^n * (b^2 - n) ∧
      ∀ K : Graph n, K ≤ cube n → (2:ℝ)^n*(n+b) ≤ 4*(K.edgeSet.ncard : ℝ) →
        mono H ≤ mono K := by
  have z : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 2*d ≤ m by omega)))
  obtain ⟨u,v,t,w⟩ := family_sum hm r
  rw [← hn,← hb] at t
  rw [← hb] at w
  obtain ⟨H,h,e,_,q⟩ := t.graph
  rw [w] at q
  refine ⟨H,h,e,q,?_⟩
  intro K k l
  have s := Chroma.lower k l z
  exact_mod_cast (show (mono H : ℝ) ≤ mono K by linarith only [q,s])

theorem erdos_86_mono_binary (r : ℕ) :
    ∃ H : Graph (4^r), H ≤ cube (4^r) ∧
      4 * (H.edgeSet.ncard : ℝ) = 2^(4^r : ℕ)*((4:ℝ)^r + 2^r) ∧
      squareCount H = 0 ∧ squareCount (cube (4^r) \ H) = 0 := by
  obtain ⟨H,h,e,w,_⟩ := erdos_86_mono_exact (m := 1) (n := 4^r) (d := 0) (r := r)
    (by decide) (by simp) (b := 2^r) (by simp)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at e w
  have u : ((2:ℝ)^r)^2 = 4^r := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [u,sub_self,mul_zero] at w
  have k : mono H = 0 := by exact_mod_cast (show (mono H:ℝ) = 0 by linarith only [w])
  exact ⟨H,h,e,Nat.add_eq_zero_iff.mp k⟩

#print axioms erdos_86_mono_bound
#print axioms erdos_86_mono_exact
#print axioms erdos_86_mono_binary
end Bounds86
