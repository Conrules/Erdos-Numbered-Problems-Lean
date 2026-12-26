import ErdosGraph3.SchutteLog
import ErdosGraph3.SchutteChange

/-!
# From likelihood ratios to linear constraints

A price is a Bernoulli parameter together with certified upper bounds on
the two negative log probabilities. A charge records a lower bound on the
log of a factor, so a product of factors adds their charges.
-/

noncomputable section
namespace Bounds902.Sample
open Finset Real LogCert

structure Price (hit miss : ℝ) where
  rate : Rate
  yes : -log rate.val ≤ hit
  no : -log (1-rate.val) ≤ miss

def Price.ofCert (a b u v : ℕ) (less : a < b)
    (hit : Above b a u 100000000000 35)
    (miss : Above b (b-a) v 100000000000 35) :
    Price ((u:ℝ)/100000000000) ((v:ℝ)/100000000000) := by
  have pos := hit.2.1
  have big := hit.1
  have h : (a:ℝ) < b := by exact_mod_cast less
  refine ⟨⟨(a:ℝ)/b,by positivity,(div_lt_one (by positivity)).mpr h⟩,?_,?_⟩
  · change -log ((a:ℝ)/b) ≤ _
    rw [← log_inv,inv_div]
    simpa only [Nat.cast_ofNat] using log_upper hit
  · change -log (1-(a:ℝ)/b) ≤ _
    have e := log_upper miss
    rw [show 1-(a:ℝ)/b = ((b:ℝ)-a)/b by field_simp,← log_inv,inv_div]
    simpa only [Nat.cast_ofNat,Nat.cast_sub less.le] using e

variable {a b c d s t x y : ℝ}

def Charge (s x : ℝ) : Prop := 0 < s ∧ x ≤ log s

theorem Charge.mul (h : Charge s x) (k : Charge t y) : Charge (s*t) (x+y) :=
  ⟨mul_pos h.1 k.1, by rw [log_mul h.1.ne' k.1.ne']; exact add_le_add h.2 k.2⟩

theorem Charge.le (h : Charge s x) (z : s ≤ t) : x ≤ log t :=
  h.2.trans (log_le_log h.1 z)

def fee (n m z u a b c d : ℝ) : ℝ :=
  u*a + (z-u)*b + (n-u)*c + (m-z-n+u)*d

variable {V : Type*} [DecidableEq V] {R P U : Finset V} {n : ℕ}

theorem diff_cast (sub : U ⊆ R) :
    ((R \ U).card:ℝ) = R.card - (U.card:ℝ) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add,card_sdiff_add_card_eq_card sub]

theorem inter_diff_cast (sub : U ⊆ R) (P : Finset V) :
    (((R \ U) ∩ P).card:ℝ) = (R ∩ P).card - ((U ∩ P).card:ℝ) := by
  have e : (R \ U) ∩ P = (R ∩ P) \ (U ∩ P) := by ext; simp; tauto
  rw [e, diff_cast (inter_subset_inter sub (Subset.refl _))]

theorem rest_cast (U P : Finset V) :
    ((U \ P).card:ℝ) = U.card - ((U ∩ P).card:ℝ) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add,card_sdiff_add_card_inter]

theorem split_charge (p : Price a b) (q : Price c d) (M : Finset V)
    (hu : U ∈ R.powersetCard n) (sub : U ⊆ P) :
    Charge (ratio n R P (splitRate M p.rate q.rate) U)
      (log (size n R) - fee n P.card (P ∩ M).card (U ∩ M).card a b c d) := by
  obtain ⟨sr,sz⟩ := mem_powersetCard.mp hu
  have le : n ≤ R.card := sz ▸ card_le_card sr
  refine ⟨ratio_pos le _ _ _, ?_⟩
  unfold ratio
  rw [log_mul (size_pos le).ne' (mass_pos _ _ _).ne', mass_split]
  have hp := p.rate.pos
  have hq := q.rate.pos
  have hp' := sub_pos.mpr p.rate.small
  have hq' := sub_pos.mpr q.rate.small
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow]
  have ha := mul_le_mul_of_nonneg_left p.yes (Nat.cast_nonneg (α := ℝ) (U ∩ M).card)
  have hb := mul_le_mul_of_nonneg_left p.no (Nat.cast_nonneg (α := ℝ) ((P \ U) ∩ M).card)
  have hc := mul_le_mul_of_nonneg_left q.yes (Nat.cast_nonneg (α := ℝ) (U \ M).card)
  have hd := mul_le_mul_of_nonneg_left q.no (Nat.cast_nonneg (α := ℝ) ((P \ U) \ M).card)
  simp only [rest_cast,inter_diff_cast sub,diff_cast sub,sz] at hb hc hd ⊢
  unfold fee
  linarith only [ha,hb,hc,hd]

theorem plain_charge (p : Price a b) (hu : U ∈ R.powersetCard n) (sub : U ⊆ P) :
    Charge (ratio n R P (fun _ => p.rate) U)
      (log (size n R) - ((n:ℝ)*a + ((P.card:ℝ)-n)*b)) := by
  have h := split_charge p p ∅ hu sub
  have e : splitRate (∅ : Finset V) p.rate p.rate = fun _ => p.rate := by
    funext i
    simp [splitRate]
  rw [e] at h
  convert h using 1
  unfold fee
  ring

end Bounds902.Sample
