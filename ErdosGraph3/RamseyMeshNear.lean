import ErdosGraph3.RamseyMeshRatio

/-!
# Obtaining a small multiplicative step

Successive terms of a converging subsequence give a ratio near one.
If the ratio is below one, raise it to a suitable power and double.
-/

noncomputable section
namespace RamseyGaps.Mesh
open Filter Real
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

lemma near (p : 1 < z) :
    ∃ a b : ℕ, 0 < a ∧ 1/z < (3:ℝ)^a / 2^b ∧ (3:ℝ)^a / 2^b < z := by
  obtain ⟨x,u,φ,m,h⟩ := isCompact_Icc.tendsto_subseq bounded
  have t : 0 < x := lt_of_lt_of_le zero_lt_one u.1
  have g := (h.comp (tendsto_add_atTop_nat 1)).div h t.ne'
  rw [div_self t.ne'] at g
  have v := (div_lt_one (by linarith : 0 < z)).mpr p
  obtain ⟨n,i,j⟩ := ((g.eventually (lt_mem_nhds v)).and
    (g.eventually (gt_mem_nhds p))).exists
  have l := m (Nat.lt_succ_self n)
  refine ⟨φ (n+1)-φ n,index (φ (n+1))-index (φ n),Nat.sub_pos_of_lt l,?_⟩
  rw [←ratio l]
  exact ⟨i,j⟩

lemma reverse (ha : 0 < a) (hb : 1 < (2:ℝ)^b / 3^a) (l : (2:ℝ)^b / 3^a < 2) :
    ∃ c d : ℕ, 1 < (3:ℝ)^c / 2^d ∧ (3:ℝ)^c / 2^d < 2^b / 3^a := by
  let y := (2:ℝ)^b / 3^a
  obtain ⟨j,h,r⟩ := exists_nat_pow_near (show (1:ℝ) ≤ 2 by norm_num) hb
  have pj : 0 < j := by
    by_contra! v
    rw [show j = 0 by omega,pow_one] at r
    linarith
  have pb : 0 < b := by
    by_contra! v
    rw [show b = 0 by omega,pow_zero] at hb
    exact hb.not_ge (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos pb pj).ne'
  have eq : (3:ℝ)^(a*j) / 2^d = 2 / y^j := by
    unfold y
    rw [div_pow,←pow_mul,←pow_mul,e,pow_succ]
    field_simp
  refine ⟨a*j,d,?_⟩
  have p : 0 < y := by unfold y;positivity
  constructor
  · refine lt_of_le_of_ne ?_ ?_
    · rw [eq,one_le_div (pow_pos p j)]
      exact h
    intro w
    exact distinct (Nat.mul_pos ha pj) d ((div_eq_one_iff_eq (by positivity)).mp w.symm)
  rw [eq,div_lt_iff₀ (pow_pos p _)]
  rw [pow_succ'] at r
  exact r
#print axioms near
#print axioms reverse
end RamseyGaps.Mesh
