import ErdosGraph3.CubeFlagsRoot

/-!
# The cost of a valid test averaged over ordered triples

Every edge of a formal three-cube occurs once in its three
sectors. Average over the root, and then use cyclic symmetry
of a sum over the three directions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Flags

variable {V : Type*} [LinearOrder V] [Fintype V] {f : Rules V}
  {i j k : V} {x : Finset V} {T : Test} {L A B C : ℕ} {l : Factors}

def triples {U : Type*} [Fintype U] (F : U → U → U → ℝ) := ∑ i, ∑ j, ∑ k, F i j k

theorem rotate {U : Type*} [Fintype U] (F : U → U → U → ℝ) :
    triples (fun i j k => F j k i) = triples F := by
  unfold triples
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem root (v : Valid T L) (h : Blind univ f) (i j k : V) :
    3 * (L:ℝ) ≤ charge T f i j k + charge T f j k i + charge T f k i j := by
  have u := (uniform V).mono (around v f i j k)
  rw [(uniform _).const,(uniform _).add,(uniform _).add,panel_mean h,panel_mean h,panel_mean h] at u
  linarith

theorem lower (v : Valid T L) (h : Blind univ f) :
    (Fintype.card V:ℝ)^3 * L ≤ triples (charge T f) := by
  have u : (∑ _i : V, ∑ _j : V, ∑ _k : V, 3*(L:ℝ)) ≤
      triples (charge T f) + triples (fun i j k => charge T f j k i) +
        triples (fun i j k => charge T f k i j) := by
    unfold triples
    simp only [← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => root v h i j k
  rw [rotate (fun i j k => charge T f j k i),rotate (charge T f)] at u
  simp only [sum_const,card_univ,nsmul_eq_mul] at u
  linarith only [u]

end Flags

#print axioms Flags.rotate
#print axioms Flags.root
#print axioms Flags.lower
end Bounds86
