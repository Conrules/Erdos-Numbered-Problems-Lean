import ErdosGraph3.OddNorm
import ErdosGraph3.OddLabels

/-!
# Sampling both parity distances

The envelope at a centre is the Euclidean length of the two parity
amplitudes. This gives an exact expression for the numerator, even
at centres where both distances are finite.
-/

namespace Bounds609
open Real Finset Sample SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} {L T : ℕ} {p : ℝ}

def envelope (G : SimpleGraph V) (p : ℝ) (x z : V) : ℝ :=
  √(pw G p true x z ^ 2 + pw G p false x z ^ 2)
def inverse (ξ : V → Fin L) (z : V) : ℝ := 1 / den (ξ z)

omit [Nonempty V] [Fintype V] in
theorem envelope_self (G : SimpleGraph V) (p : ℝ) (x : V) : 1 ≤ envelope G p x x := by
  have h : pw G p false x x = 1 := by
    obtain ⟨h1,h2⟩ := PR_self (G := G) x
    simp [pw,h1,h2]
  unfold envelope
  rw [h, Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (pw G p true x x)]

omit [Nonempty V] in
theorem amp_energy (G : SimpleGraph V) (p : ℝ) (x : V) (ξ : V → Fin L) (z : V) :
    Fv G p (inverse ξ) true x z ^ 2 + Fv G p (inverse ξ) false x z ^ 2 =
      amp (envelope G p x) ξ z ^ 2 := by
  rw [Fv_sq,Fv_sq,amp,div_pow,envelope,Real.sq_sqrt (by positivity),inverse]
  ring

private lemma cancellation {a b w δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 ≤ w) (h1 : w ≤ 1) (hd : a ≤ δ ∨ b ≤ δ) :
    |w*(b-a)| ≤ w*(a+b) ∧ w*(a+b) ≤ |w*(b-a)| + 2*δ := by
  rw [abs_mul, abs_of_nonneg hw]
  have h : |b-a| ≤ a+b := by rw [abs_le]; constructor <;> linarith
  refine ⟨mul_le_mul_of_nonneg_left h hw, ?_⟩
  rcases hd with h|h
  · nlinarith [le_abs_self (b-a),mul_le_mul_of_nonneg_right h1 ha]
  · nlinarith [neg_abs_le (b-a),mul_le_mul_of_nonneg_right h1 hb]

theorem peak_lower (G : SimpleGraph V) (p : ℝ) (x : V) (ξ : V → Fin L) :
    1/(L:ℝ) ≤ peak (envelope G p x) ξ := by
  refine le_trans ?_ (amp_le_peak _ _ x)
  exact div_le_div₀ (sqrt_nonneg _) (envelope_self G p x) (den_pos _) (den_le _)

theorem energy_bound (hp : 0 < p) (hp1 : p ≤ 1)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → 2*T < c.length)
    (hL : 0 < L) (hδ : 2 * p^(2*T) * (L:ℝ)^2 ≤ 1/50)
    (x : V) (ξ : V → Fin L) {n : ℝ} (hn : 0 ≤ n)
    (hs : n^2 = ∑ z, uv G p (inverse ξ) x z ^ 2) :
    0 < n ∧ (49/50)^2 * ((∑ z, (Fv G p (inverse ξ) true x z ^ 2 +
      Fv G p (inverse ξ) false x z ^ 2)) / n) ≤
      4/3 * score (envelope G p x) ξ + 1/2 := by
  let μ := envelope G p x
  let M := peak μ ξ
  have hM : 1/(L:ℝ) ≤ M := peak_lower _ _ _ _
  have mp : 0 < M := lt_of_lt_of_le (by positivity) hM
  have err : 2 * p^(2*T) ≤ M^2/50 := by
    have h1 := pow_le_pow_left₀ (by positivity) hM 2
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at h1
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (L:ℝ)^2 by positivity)
    linarith
  have coord (z : V) :
      |uv G p (inverse ξ) x z| ≤ amp μ ξ z ^ 2 ∧ amp μ ξ z ^ 2 ≤ M^2 ∧
      amp μ ξ z ^ 2 ≤ |uv G p (inverse ξ) x z| + M^2/50 := by
    have hi : (inverse ξ z)^2 ≤ 1 :=
      pow_le_one₀ (div_nonneg zero_le_one (den_pos _).le) ((div_le_one (den_pos _)).mpr (one_le_den _))
    have ho := pw_small hp.le hp1 hno x z
    have hc := cancellation (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hi ho.symm
    have he : amp μ ξ z ^ 2 = (inverse ξ z)^2 *
        (pw G p true x z ^ 2 + pw G p false x z ^ 2) := by
      rw [← amp_energy,Fv_sq,Fv_sq,mul_add]
    have ha : 0 ≤ amp μ ξ z := div_nonneg (sqrt_nonneg _) (den_pos _).le
    refine ⟨?_,pow_le_pow_left₀ ha (amp_le_peak μ ξ z) 2,?_⟩
    · rw [uv,he]
      exact hc.1
    · rw [uv,he]
      exact hc.2.trans (add_le_add_right err _)
  obtain ⟨z,_,hz⟩ := exists_mem_eq_sup' univ_nonempty (amp μ ξ)
  change M = amp μ ξ z at hz
  have h := mass_ratio (a := fun z => amp μ ξ z ^ 2) (pow_pos mp 2)
    hn hs ⟨z,by rw [hz]⟩ coord
  simp_rw [amp_energy,score,div_pow]
  rw [div_pow] at h
  exact h

#print axioms energy_bound
end
end Bounds609
