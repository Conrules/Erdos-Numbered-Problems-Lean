import ErdosGraph3.TreePriceWeight

/-!
# Verification of the four weight ratios

Divide a split inequality by the parent weight. The four ratios
then satisfy the comparison lemma with opposite biases and a
common correction. This discharges the scalar recurrence.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

variable {A B : ℝ}

variable {i j m n k h : ℕ}

lemma fraction (p : 0 < i) (q : i < m) :
    (i:ℝ)/m + ((m-i:ℕ):ℝ)/m = 1 := by
  have a := p.trans q
  rw [←add_div,Nat.cast_sub q.le,add_sub_cancel,div_self (by positivity)]

lemma part (p : 0 < i) (q : i < m) (g : 0 < n) :
    Control (angle m n) (error m n) ((i:ℝ)/m) (weight i n / weight m n) := by
  have k := p.trans q
  have v : (0:ℝ) < m := by positivity
  have a : space m n + log ((i:ℝ)/m) = space i n := by
    rw [log_div (by positivity) v.ne']
    unfold space
    ring
  have b : gap m n - log ((i:ℝ)/m) = gap i n := by
    rw [log_div (by positivity) v.ne']
    unfold gap
    ring
  have t := ratio (div_pos (by positivity : (0:ℝ) < i) v)
    ((div_le_one v).mpr (Nat.cast_le.mpr q.le))
    (show 1 ≤ space m n + log ((i:ℝ)/m) by rw [a]; exact (spacing p g).1) (gap m n)
  rw [a,b] at t
  exact t

lemma other (p : 0 < j) (q : j < n) (g : 0 < m) :
    Control (-(angle m n)) (error m n) ((j:ℝ)/n) (weight m j / weight m n) := by
  have t := part p q g
  obtain ⟨a,b,d⟩ := exchange m n
  rw [a,b,d,(exchange m j).1] at t
  exact t

theorem envelope : Envelope weight := by
  refine ⟨fun _ _ a b _ => one_le_weight a b,?_⟩
  intro m n i j a b p q
  have v := a.trans b
  have t := p.trans q
  have h := branches (weight_tilt v t) (fraction a b) (fraction p q)
    (part a b t) (part (by omega) (by omega) t)
    (other p q v) (other (by omega) (by omega) v)
  rw [←add_div,←add_div,div_le_one (weight_pos _ _),div_le_one (weight_pos _ _)] at h
  exact min_le_iff.mpr h

#print axioms part
#print axioms other
#print axioms envelope
end Bounds564.Profile
