import ErdosGraph3.RamseyMeshAccuracy

/-!
# A criterion using powers of two and one other dilation

For nonnegative f with n f(n) increasing, it suffices to know the
limit along powers of two and to rule out asymptotic drops at 3n.
-/

noncomputable section
namespace RamseyGaps.Mesh
open Filter Real
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

variable {f : ℕ → ℝ}

lemma close (h : Rising f) (p : 1 < z)
    (a : z*(r-ε) < r - 2*(ε/4)) (b : z*(r+ε/4)+ε/4 < r+ε)
    (l : ∀ i ≥ K, |f (2^i)-r| < ε/4 ∧ ∀ j ≤ J, f (2^i) ≤ f (3^j*2^i)+ε/4)
    (u : ∀ j ≤ J, f n ≤ f (3^j*n)+ε/4)
    (q : 0 < n) (t : bracket z J K n) : |f n-r| < ε := by
  obtain ⟨⟨j,s,i,g,d,e⟩,⟨j',s',i',g',d',e'⟩⟩ := t
  have zp : 0 < z := by linarith
  rw [abs_lt]
  constructor
  · have x := h.compare (by positivity) d (by push_cast;exact e)
    have w := (abs_lt.mp (l i g).1).1
    by_contra! v
    linarith only [a,x,w,(l i g).2 j s,mul_le_mul_of_nonneg_left v zp.le]
  have x := h.compare (by positivity) d' (by push_cast;exact e')
  have w := (abs_lt.mp (l i' g').1).2
  linarith only [b,x,u j' s',mul_lt_mul_of_pos_left w zp]

theorem criterion (h : Rising f) :
    Tendsto f atTop (𝓝 r) ↔ Dyadic f r ∧ NoDrop f := by
  refine ⟨necessary,?_⟩
  rintro ⟨t,g⟩
  rw [Metric.tendsto_nhds]
  intro ε p
  have w : 0 < ε/4 := by positivity
  obtain ⟨z,q,a,b⟩ := room p r
  obtain ⟨J,j⟩ := covering q
  have v := g.uniform J w
  have y : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have u := (Metric.tendsto_nhds.mp t) _ w
  simp only [Real.dist_eq] at u
  obtain ⟨K,l⟩ := eventually_atTop.1 (u.and (y.eventually v))
  filter_upwards [v,eventually_gt_atTop 0,j K] with n c i e
  rw [Real.dist_eq]
  exact close h q a b l c i e
#print axioms close
#print axioms criterion
end RamseyGaps.Mesh
