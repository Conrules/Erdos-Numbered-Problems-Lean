import ErdosGraph3.RamseyMeshNear

/-!
# Approximating each ratio between one and two

Choose one step strictly between 1 and z. Finitely many of its
powers suffice on the full interval, independently of the scale.
-/

noncomputable section
namespace RamseyGaps.Mesh
open Filter Real
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

theorem mesh (p : 1 < z) : ∃ a b : ℕ, 1 < (3:ℝ)^a / 2^b ∧ (3:ℝ)^a / 2^b < z := by
  let w := min z 2
  have q : 1 < w := lt_min p (by norm_num)
  have wp : 0 < w := by linarith
  obtain ⟨a,b,f,l,r⟩ := near q
  have h : (2:ℝ)^b / 3^a < w := by
    rw [div_lt_div_iff₀ wp (by positivity)] at l
    rw [div_lt_iff₀ (by positivity)]
    linarith only [l]
  have v := min_le_left z (2:ℝ)
  rcases lt_or_gt_of_ne (distinct f b) with t|t
  · obtain ⟨c,d,u,k⟩ := reverse f ((one_lt_div (by positivity)).mpr t)
      (lt_of_lt_of_le h (min_le_right _ _))
    exact ⟨c,d,u,k.trans (h.trans_le v)⟩
  exact ⟨a,b,(one_lt_div (by positivity)).mpr t,r.trans_le v⟩

lemma grid (p : 1 < (3:ℝ)^a / 2^b) (w : (3:ℝ)^a / 2^b < z)
    (h : 2 < ((3:ℝ)^a / 2^b)^J)
    (l : 0 < y) (q : y ≤ x) (r : x ≤ 2*y) :
    ∃ j ≤ J, (3:ℝ)^(a*j)*y ≤ 2^(b*j)*x ∧
      2^(b*j)*x < z * (3^(a*j)*y) := by
  obtain ⟨j,u,v⟩ := exists_nat_pow_near ((one_le_div l).mpr q) p
  have e : x/y ≤ 2 := (div_le_iff₀ l).mpr r
  have g : j ≤ J := by
    by_contra! t
    exact h.not_ge ((pow_le_pow_right₀ p.le t.le).trans (u.trans e))
  refine ⟨j,g,?_,?_⟩
  · rw [div_pow,←pow_mul,←pow_mul,div_le_div_iff₀ (by positivity) l] at u
    linarith only [u]
  rw [pow_succ'] at v
  have bnd := v.trans (mul_lt_mul_of_pos_right w (pow_pos (by linarith) _))
  rw [div_pow,←pow_mul,←pow_mul,←mul_div_assoc,div_lt_div_iff₀ l (by positivity)] at bnd
  linarith only [bnd]
#print axioms mesh
#print axioms grid
end RamseyGaps.Mesh
