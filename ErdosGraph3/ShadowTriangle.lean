import ErdosGraph3.ShadowSlot

/-!
# An upper bound on rooted triangles in a linear shadow

We count ordered pairs of neighbours and use the partner
involution in each coordinate to sum the four cross-pair
indicators. Here d is the shadow degree, twice the original
hypergraph degree.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

variable [Fintype V] {G : SimpleGraph V}

def nbr (G : SimpleGraph V) (i : V) := univ.filter (G.Adj i)

@[simp] lemma mem_nbr : x ∈ nbr G i ↔ G.Adj i x := by
  simp [nbr]

def deg (G : SimpleGraph V) (i : V) : ℝ := #(nbr G i)

def inside (G : SimpleGraph V) (i : V) : ℝ := weight G.Adj (nbr G i) (nbr G i)

lemma deg_sum (G : SimpleGraph V) (i : V) : deg G i = ∑ x, unitAt G.Adj i x := by
  simp [deg,nbr,unitAt]

lemma mate_sum (k : Linear H) (i : V) (f : V → ℝ) :
    ∑ x ∈ nbr (graph H) i, f (mate H i x) = ∑ x ∈ nbr (graph H) i, f x := by
  have s (x : V) (p : x ∈ nbr (graph H) i) :
      mate H i x ∈ nbr (graph H) i := mem_nbr.mpr (covered (mem_nbr.mp p)).turn.edge
  have r (x : V) (p : x ∈ nbr (graph H) i) : mate H i (mate H i x) = x :=
    mate_mate k (mem_nbr.mp p)
  exact sum_bij' (fun x _ => mate H i x) (fun x _ => mate H i x) s s r r (fun _ _ => rfl)

lemma within (h : BES H) (k : Linear H) (i u : V) (b : (graph H).Adj i u) :
    2 * ∑ x ∈ nbr (graph H) i, unitAt (graph H).Adj x u +
    2 * ∑ x ∈ nbr (graph H) i, unitAt (graph H).Adj x (mate H i u) ≤
    deg (graph H) i + 2 := by
  have m := sum_le_sum (s := nbr (graph H) i) (fun x p => slot h k (mem_nbr.mp p) b)
  simp only [sum_add_distrib,sum_const, nsmul_eq_mul, mul_one,
    sum_ite_eq',mem_nbr,b,(covered b).turn.edge,ite_true] at m
  rw [mate_sum k i (fun x => unitAt (graph H).Adj x u),
    mate_sum k i (fun x => unitAt (graph H).Adj x (mate H i u))] at m
  unfold deg
  linarith only [m]

theorem triangle_cap (h : BES H) (k : Linear H) (i : V) :
    4*inside (graph H) i ≤ deg (graph H) i ^ 2 + 2*deg (graph H) i := by
  have m := sum_le_sum (s := nbr (graph H) i)
    (fun u b => within h k i u (mem_nbr.mp b))
  rw [sum_add_distrib,← mul_sum,← mul_sum,
    mate_sum k i (fun u => ∑ x ∈ nbr (graph H) i, unitAt (graph H).Adj x u),
    sum_const,nsmul_eq_mul] at m
  rw [inside,weight_sum]
  unfold degreeIn
  rw [sum_comm]
  unfold deg at *
  linarith only [m]

#print axioms deg_sum
#print axioms mate_sum
#print axioms triangle_cap
end Bounds1178
