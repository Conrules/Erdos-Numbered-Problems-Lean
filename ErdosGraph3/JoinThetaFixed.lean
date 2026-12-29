import ErdosGraph3.JoinThetaUniform

/-!
# Erdős 766. The 8/5 upper bound

At each k≥8, the larger of the two thresholds after allowing
for the one-edge shift is O(n^(8/5)) throughout 2l+14 ≤ 5k.
Use the largest possible number of paths and at most one leaf.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

open Bounds766.Growth Filter
open scoped ENat
variable {n t j k l : ℕ}

theorem witness (n : ℕ) (size : 4+2*t+j = k) (fit : l ≤ 5*t+2*j+3) :
    ∃ G : SimpleGraph (Fin n), ¬cone t j ⊑ G ∧ fixed n k l ≤ G.edgeSet.ncard ∧
      forcingNumber n k l - 1 ≤ fixed n k l := by
  let f : Nodes t j ≃ Fin k :=
    Fintype.equivOfCardEq (by rw [cone_order,Fintype.card_fin,size])
  let H := (cone t j).map f.toEmbedding
  have e : H.edgeSet.ncard = 5*t+2*j+3 := by
    unfold H
    rw [edgeSet_map,
      Set.ncard_image_of_injective _ f.toEmbedding.sym2Map.injective,cone_edges]
  obtain ⟨G,w,u⟩ := maximal_free n (H := H) (by omega)
  have link : H ⊑ cone t j := (Iso.map f (cone t j)).symm.isContained
  have a : l ≤ H.edgeSet.ncard := fit.trans_eq e.symm
  obtain ⟨J,_,h⟩ := minimum n (a.trans (cap H))
  refine ⟨G,fun c => w (link.trans c),?_⟩
  rw [u,fixed,← h,ENat.toNat_natCast]
  exact ⟨by exact_mod_cast h.le.trans (fixed_bound n a),
    by exact_mod_cast (variable_le_fixed n k l).trans h.ge⟩

theorem erdos_766_join (n : ℕ) (ht : 2 ≤ t) (size : 4+2*t+j = k) (fit : l ≤ 5*t+2*j+3) :
    forcingNumber n k l - 1 ≤ fixed n k l ∧
    2*(fixed n k l:ℝ) ≤ (coeff t:ℝ)^((1:ℝ)/5)*(n:ℝ)^((8:ℝ)/5) +
      4*(coeff t:ℝ)^((4:ℝ)/15)*(n:ℝ)^((22:ℝ)/15) +
      ((linear t j:ℝ)/(coeff t:ℝ)^((1:ℝ)/5))*(n:ℝ)^((7:ℝ)/5) := by
  obtain ⟨G,h,u,v⟩ := witness n size fit
  have e := cone_free ht h
  rw [Fintype.card_fin] at e
  exact ⟨v,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u) (by norm_num : (0:ℝ) ≤ 2)).trans e⟩

theorem join_power (hn : 1 ≤ n) (ht : 2 ≤ t) (size : 4+2*t+j = k) (fit : l ≤ 5*t+2*j+3) :
    (fixed n k l)^5 ≤ (5*coeff t+linear t j)^5*n^8 := by
  obtain ⟨G,h,u,_⟩ := witness n size fit
  have e := (moments (by omega : 0 < t) h).power (coeff_pos ht) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at e
  exact (Nat.pow_le_pow_left (by omega : fixed n k l ≤ 2*G.edgeSet.ncard) _).trans e

theorem erdos_766_join_range (hn : 1 ≤ n) (hk : 8 ≤ k) (fit : 2*l+14 ≤ 5*k) :
    (fixed n k l)^5 ≤
      (5*coeff ((k-4)/2)+linear ((k-4)/2) ((k-4)%2))^5*n^8 :=
  join_power hn (by omega) (by omega) (by omega)

#print axioms erdos_766_join
#print axioms join_power
#print axioms erdos_766_join_range
end Bounds766.Join
