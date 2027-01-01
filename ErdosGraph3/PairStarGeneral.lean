import ErdosGraph3.PairStarPadding

/-!
# Pair stars of arbitrary finite positive size

With n leaves and 16nδ at most b, indicator rectangles of
precision exp(-H) give a common exceptional probability exp(-R).
Outside it the joint mean is at most 1+b, and if each leaf
mean is at least 1-b, the two-sided tolerance is 8n²b. The
sharp exponent threshold is explicit in budget and paddedSize.
This treats the pair-test case of Lemma 2.2 in Hexagon
2612.02598v2. It leaves the full splitting lemma unresolved.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

theorem embedded (e : I ↪ idx m) (σ : Law X) (μ : Law V)
    (S : I → Law X) (F : I → X → V → ℝ)
    (w : Range (2^m) L δ b)
    (u : ∀ i x v, 0 ≤ F i x v ∧ F i x v ≤ exp L)
    (v : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H)))
    (y : budget (2^m) L b R ≤ H) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b (tol (2^m) b)) ≤ exp (-R) := by
  have d := dyadic w (padded μ S F e σ w.cap w.nonneg u v) y
  have a := project (addLeaves S e σ) e
    (exception μ (kernel F) (large μ F b) b (tol (2^m) b))
  rw [add_same] at a
  rw [←a]
  refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_) d
  intro x h
  have t : z μ (star m (pad F e)) x = z μ (kernel F) (view e x) := by
    unfold z
    rw [star_pad]
  unfold exception
  rw [t,large_pad _ _ _ _ w.bpos.le]
  exact h

def paddedSize (n : ℕ) := 2^(Nat.log 2 n + 1)

lemma pad_interval (n : ℕ) (h : 0 < n) : n ≤ paddedSize n ∧ paddedSize n ≤ 2*n := by
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le,?_⟩
  rw [paddedSize,pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 h.ne')

theorem pair_stars (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ)
    (q : Fintype.card I = n) (h : 0 < n)
    (l : 0 < b) (t : b ≤ 1) (d : 0 ≤ δ) (k : δ ≤ L) (j : 16*n*δ ≤ b)
    (u : ∀ i x v, 0 ≤ F i x v ∧ F i x v ≤ exp L)
    (v : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H)))
    (y : budget (paddedSize n) L b R ≤ H) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b (8*(n:ℝ)^2*b)) ≤ exp (-R) := by
  obtain ⟨j₀,j₁⟩ := pad_interval n h
  have t₁ : (paddedSize n:ℝ) ≤ 2*n := by exact_mod_cast j₁
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (idx (Nat.log 2 n+1)) by rw [idx_size,q]; exact j₀)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (q.symm ▸ h)
  have w : Range (paddedSize n) L δ b := by
    refine ⟨d.trans k,l,t,d,k,?_⟩
    linarith only [mul_le_mul_of_nonneg_right t₁ d,j]
  have z := embedded e (S i) μ S F w u v y
  have a : tol (paddedSize n) b ≤ 8*(n:ℝ)^2*b := mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_pow_left₀ (by positivity) t₁ 2]) l.le
  refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_) z
  rintro x (g|⟨g,f⟩)
  · exact .inl g
  exact .inr ⟨g,a.trans_lt f⟩

#print axioms embedded
#print axioms pair_stars
end Bounds562.Star
