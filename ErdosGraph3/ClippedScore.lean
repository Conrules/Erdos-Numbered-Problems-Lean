import ErdosGraph3.OverlapEmbed

/-!
# Entropy credit for a bounded weight

Keep a surviving weight divided by its survival probability, up to the
cap M. Charge x log x / log M against the mass x. The resulting score is
zero at the cap and at zero, and truncation can only help the lower bound.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {z i j : V}

def Sites (B : Finset V) (w : V → ℝ) (M : ℝ) : Prop :=
  ∀ i ∈ B, (w i = 0 ∨ 1 ≤ w i) ∧ w i ≤ M

def score (M x : ℝ) := x - x*log x/log M

def clip (P : Law B) (G : SimpleGraph V) (M : ℝ) (w : V → ℝ) (z i : V) :=
  min M (P.row G w z i)

lemma Sites.bound (b : Sites B w M) : Bounded B w M := by
  intro i hi
  obtain ⟨e,c⟩ := b i hi
  exact ⟨by rcases e with e|e <;> linarith,c⟩

@[simp] lemma score_zero (M : ℝ) : score M 0 = 0 := by simp [score]
@[simp] lemma score_one (M : ℝ) : score M 1 = 1 := by simp [score]

lemma score_clip (m : 1 < M) (x : ℝ) : score M x ≤ score M (min M x) := by
  rcases le_total x M with s|s
  · rw [min_eq_right s]
  have mp : 0 < M := one_pos.trans m
  have lp := log_pos m
  have xp := mp.trans_le s
  rw [min_eq_left s,score,score,mul_div_cancel_right₀ _ lp.ne',sub_self,sub_nonpos,
    le_div_iff₀ lp]
  exact mul_le_mul_of_nonneg_left (log_le_log mp s) xp.le

lemma Sites.score_range (b : Sites B w M) (m : 1 < M) (hi : i ∈ B) :
    0 ≤ score M (w i) ∧ score M (w i) ≤ w i := by
  obtain ⟨e,c⟩ := b i hi
  rcases e with eq|one
  · simp [eq]
  have ip := one_pos.trans_le one
  have lp := log_pos m
  have nn := log_nonneg one
  unfold score
  constructor
  · rw [sub_nonneg,div_le_iff₀ lp]
    exact mul_le_mul_of_nonneg_left (log_le_log ip c) ip.le
  exact sub_le_self _ (by positivity)

lemma Sites.scores (b : Sites B w M) (m : 1 < M) :
    Bounded B (fun i => score M (w i)) M := by
  intro i hi
  obtain ⟨p,e⟩ := b.score_range m hi
  exact ⟨p,e.trans (b i hi).2⟩

lemma Sites.next (b : Sites B w M) (m : 1 < M) (s : P.Safe G) (z : V) :
    Sites B (clip P G M w z) M := by
  intro i hi
  refine ⟨?_,min_le_left ..⟩
  unfold clip Law.row
  split
  · exact Or.inl (min_eq_right (one_pos.trans m).le)
  rcases (b i hi).1 with e|e
  · left
    rw [Law.raised,e,zero_div,min_eq_right (one_pos.trans m).le]
  exact Or.inr (le_min m.le (e.trans (s.gain hi (b.bound i hi).1).1))

#print axioms score_clip
#print axioms Sites.score_range
#print axioms Sites.next
end Bounds567.Packing.Clipped
