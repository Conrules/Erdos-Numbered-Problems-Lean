import ErdosGraph3.ShadowEnergyHit

/-!
# Selecting a group of vertices with fresh columns

Keep only incidences whose score exceeds the margin
and whose other vertices avoid the used columns.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

def select (G : SimpleGraph V) (B : V → V → Finset V) (h κ : ℕ) (r : ℝ)
    (A C : Finset V) (i : V) :=
  A.filter fun x => 2*(h:ℝ)^2*r < load B h κ (mean G A) i x ∧ Disjoint (B i x) C

lemma selected (a : x ∈ select G B h κ r A C i) :
    x ∈ A ∧ 2*(h:ℝ)^2*r < load B h κ (mean G A) i x ∧ Disjoint (B i x) C :=
  mem_filter.mp a

lemma System.selected_adj (b : System G B h κ) (q : 0 < r)
    (a : x ∈ select G B h κ r A C i) : G.Adj i x := by
  have t : 0 < load B h κ (mean G A) i x := lt_of_le_of_lt (by positivity) (selected a).2.1
  by_contra e
  have m : B i x = ∅ := eq_empty_of_forall_notMem fun _ p => e (b.edge p)
  simp [load,m] at t

lemma fresh (G : SimpleGraph V) (B : V → V → Finset V) (h κ : ℕ) (r : ℝ)
    (A C : Finset V) (i : V) :
    Disjoint (support B i (select G B h κ r A C i)) C := by
  refine disjoint_left.mpr ?_
  intro y a d
  obtain ⟨x,t,p⟩ := mem_biUnion.mp a
  exact disjoint_left.mp (selected t).2.2 p d

lemma System.charge (b : System G B h κ) (p : 1 ≤ h) (q : 0 < r)
    (i : V) (A C : Finset V) (x : V) (a : x ∈ A) :
    load B h κ (mean G A) i x ≤
      2*(h:ℝ)^2*r + h*hit B C i x + if x ∈ select G B h κ r A C i then (h:ℝ) else 0 := by
  have l := b.load_le p (fun y => (mean_unit G A y).2) i x
  have k : 0 ≤ 2*(h:ℝ)^2*r := by positivity
  have w := mul_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h) (hit_nn B C i x)
  by_cases s : x ∈ select G B h κ r A C i
  · rw [if_pos s]
    linarith only [l,k,w]
  rw [if_neg s,add_zero]
  by_cases g : Disjoint (B i x) C
  · have u : load B h κ (mean G A) i x ≤ 2*(h:ℝ)^2*r :=
      le_of_not_gt fun t => s (mem_filter.mpr ⟨a,t,g⟩)
    exact u.trans (le_add_of_nonneg_right w)
  exact l.trans ((le_mul_of_one_le_right (by positivity) (hit_one g)).trans
    (le_add_of_nonneg_left k))

#print axioms System.selected_adj
#print axioms fresh
#print axioms System.charge
end Bounds1178.Energy
