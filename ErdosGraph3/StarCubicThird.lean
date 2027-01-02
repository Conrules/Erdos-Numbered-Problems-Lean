import ErdosGraph3.StarCubicMass

/-!
# A cubic mixed trace from pairs of triples

For a pair of three-element sets, at most six ordered
cross edges are possible by the four-cycle restriction.
Apply this to the two defect neighbourhoods of every
oriented defect edge to bound tr(AD³).
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

variable {S T : Finset V}

theorem six (g : Thin G) (a : #S = 3) (b : #T = 3) :
    ∑ x ∈ T, hit G S x ≤ 6 := by
  have r (x : V) : 4*hit G S x ≤ hit G S x * (hit G S x-1) + 6 := by
    rw [hit_card]
    let t := #(S ∩ G.neighborFinset x)
    have : t ≤ 2 ∨ 3 ≤ t := by omega
    change 4*(t:ℝ) ≤ (t:ℝ) * (t-1) + 6
    rcases this with l|l
    · have w : (t:ℝ) ≤ 2 := by exact_mod_cast l
      nlinarith only [mul_nonneg (sub_nonneg.mpr w)
        (show 0 ≤ 3-(t:ℝ) by linarith only [w])]
    have w : 3 ≤ (t:ℝ) := by exact_mod_cast l
    nlinarith only [mul_nonneg (sub_nonneg.mpr w)
      (show 0 ≤ (t:ℝ)-2 by linarith only [w])]
  have q := g.pairs S T
  rw [a] at q
  have w := sum_le_sum (s := T) (fun x _ => r x)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,b] at w
  norm_num at q w
  linarith only [q,w]

def third (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (M G * (M (gap G) * (M (gap G) * M (gap G)))).trace

lemma center (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (M (gap G) * (M G * M (gap G))) x y =
      ∑ z ∈ (gap G).neighborFinset x, hit G ((gap G).neighborFinset y) z := by
  rw [M,(gap G).adjMatrix_mul_apply]
  exact sum_congr rfl fun z _ => (gap G).mul_adjMatrix_apply (M G) z y

theorem third_bound (h : Near G m 3) :
    0 ≤ third G ∧ third G ≤ 18*(Fintype.card V:ℝ) := by
  have t (x y : V) : (M (gap G) * (M G * M (gap G))) x y ∈ Set.Icc (0:ℝ) 6 := by
    rw [center]
    refine ⟨sum_nonneg (fun z _ => by rw [hit_card]; positivity),six h.thin ?_ ?_⟩
    all_goals rw [card_neighborFinset_eq_degree,h.missing]
  have g (x : V) :
      ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x ∈ Set.Icc (0:ℝ) 18 := by
    rw [show ((M (gap G) * (M G * M (gap G))) * M (gap G)) x x =
      ∑ y ∈ (gap G).neighborFinset x, (M (gap G) * (M G * M (gap G))) x y from
        (gap G).mul_adjMatrix_apply _ _ _]
    refine ⟨sum_nonneg fun y _ => (t x y).1,?_⟩
    have v := sum_le_sum (s := (gap G).neighborFinset x) (fun y _ => (t x y).2)
    rw [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing] at v
    exact v.trans (by norm_num)
  rw [third,← mul_assoc,← mul_assoc,trace_mul_comm,← mul_assoc,trace]
  simp only [diag_apply]
  refine ⟨sum_nonneg fun x _ => (g x).1,?_⟩
  have b := sum_le_sum (s := univ) (fun x _ => (g x).2)
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm] at b
  exact b
#print axioms six
#print axioms center
#print axioms third_bound
end Bounds552.Cubic
