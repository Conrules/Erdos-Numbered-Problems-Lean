import ErdosGraph3.SparseRankScale

/-!
# Finite estimates for both error terms

At fixed vertex count all configurations fit into one bucket.
Use the exact exponent for the tight sets and the saved power
of x to absorb the sampling multiplier on denser sets.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {a b r k n m s t : ℕ} {δ L p c x : ℝ}

variable {U I : Finset (Finset (Fin n))}

theorem strict_cost (un : Uniform r U) (hn : 0 < n) (hx : 1 ≤ x) (e : x^a = n)
    (p₀ : 0 ≤ p) (j : 1 ≤ p*x^b) (room : (p*x^b)^cap r (r+b) ≤ x) :
    badCost a b r U p ≤
      (count r (r+b):ℝ)*((cap r (r+b):ℝ)*unitSize r b n x) := by
  have z := unit_pos hn (by linarith : 0 < x) r b
  apply family_sum (by simpa using hn) (fun _ h => un.sub (mem_over.mp h).1)
    (fun _ h => (mem_over.mp h).2.2.1) _ (by positivity)
  intro A h
  rw [Fintype.card_fin]
  obtain ⟨v,_,s,w⟩ := mem_over.mp h
  exact events_small hx e w p₀ j room ((un.sub v).cap s)

theorem tight_cost (un : Uniform r U) (hn : 0 < n) (hx : 1 ≤ x) (e : x^a = n)
    (j : 1 ≤ c) (q : p*x^b = c) (d : 0 < b) :
    tieCost a b r U p ≤ (count r (r+b):ℝ)*(unitSize r b n x*c^(a+1)) := by
  have z := unit_pos hn (by linarith : 0 < x) r b
  have cp : 0 ≤ c := by linarith
  apply family_sum (by simpa using hn) (fun _ h => un.sub (mem_ties.mp h).1)
    (fun _ h => (mem_ties.mp h).2.2.1.trans (by omega)) _ (by positivity)
  intro A h
  rw [Fintype.card_fin]
  obtain ⟨_,_,s,w⟩ := mem_ties.mp h
  rw [tight_scale hx e w,q]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ j (w.bound d s)) z.le

def ambient (r n : ℕ) := (univ : Finset (Fin n)).powersetCard r

lemma ambient_uniform (r n : ℕ) : Uniform r (ambient r n) :=
  fun _ h => (mem_powersetCard.mp h).2

lemma ambient_size (r n : ℕ) : #(ambient r n) = n.choose r := by
  rw [ambient,card_powersetCard,card_univ,Fintype.card_fin]

lemma bulk (h : 2*r ≤ n) (hx : 1 ≤ x) (e : p*δ*x^b = c)
    (l : 0 ≤ L) (g : 0 ≤ δ) (hp : 0 ≤ p) :
    c*unitSize r b n x*L ≤
      (base r:ℝ)*(#(ambient r n)*p*L*δ) := by
  have xp : 0 < x := by linarith
  rw [unitSize,← e,ambient_size]
  calc
    _ = (n:ℝ)^r * (p*L*δ) := by field_simp
    _ ≤ (base r:ℝ)*n.choose r * (p*L*δ) :=
      mul_le_mul_of_nonneg_right (ambient_lower h) (by positivity)
    _ = _ := by ring

#print axioms strict_cost
#print axioms tight_cost
#print axioms bulk
end Bounds766.Rank
