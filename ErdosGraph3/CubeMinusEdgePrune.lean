import ErdosGraph3.CubeMinusEdgeMiddle
import ErdosGraph3.CubeMinusEdgeHeavy

/-!
# Removing low degree vertices

Maximize the total degree minus √(2n) times the order.
The empty set is allowed, so the argument also applies
if the original set supports few edges.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

open Real
variable {d t m C E L N R : ℝ}

variable {X Y : ℝ}

lemma delete_bound (G : SimpleGraph V) (h : x ∈ S) :
    arcs G S S ≤ arcs G (S.erase x) (S.erase x) + 2*#(into G x S) := by
  have a := arcs_erase G S h
  rw [arcs_flip G (S.erase x)] at a
  have b := arcs_erase G (S.erase x) h
  have c := into_mono G x (erase_subset x S)
  omega

lemma prune (G : SimpleGraph V) (U : Finset V) (p : 0 ≤ X) :
    ∃ S ⊆ U, (arcs G U U:ℝ) - √2*#U*X ≤ (arcs G S S:ℝ) - √2*#S*X ∧
      ∀ x ∈ S, 7*X ≤ 10*(#(into G x S):ℝ) := by
  let f (T : Finset V) := (arcs G T T:ℝ) - √2*#T*X
  have u : U ∈ U.powerset := mem_powerset.mpr Subset.rfl
  obtain ⟨S,h,m⟩ := exists_max_image U.powerset f ⟨_,u⟩
  have s := mem_powerset.mp h
  refine ⟨S,s,m U u,?_⟩
  intro x hx
  have q := m (S.erase x) (mem_powerset.mpr ((erase_subset x S).trans s))
  have v : (arcs G S S:ℝ) ≤ arcs G (S.erase x) (S.erase x) + 2*(#(into G x S):ℝ) := by
    exact_mod_cast delete_bound G hx
  have c : (#S:ℝ) = #(S.erase x) + (1:ℝ) := by exact_mod_cast (card_erase_add_one hx).symm
  unfold f at q
  rw [c] at q
  have a : 7 ≤ 5*√2 := by
    nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [q,v,mul_le_mul_of_nonneg_right a p]

theorem light_set (no : ¬cutCube ⊑ G) (hx : 64 ≤ X) (hy : Y^2 = X) (y : 0 ≤ Y)
    (s : (Fintype.card V:ℝ) = X^2) (hi : ∀ v ∈ U, 1024*D G v ≤ Fintype.card V) :
    (arcs G U U:ℝ) ≤ √2*(#U:ℝ)*X + 544*(#U:ℝ)*Y := by
  obtain ⟨S,b,c,h⟩ := prune G U (show 0 ≤ X by linarith)
  let H := G.comap (incl S)
  have e : H ⊑ G := isContained_iff_exists_le_comap.mpr ⟨incl S,le_rfl⟩
  have a : (Fintype.card S:ℝ) ≤ X^2 := by
    rw [← s,Fintype.card_coe]
    exact_mod_cast card_le_univ S
  have l (v : S) : 7*X ≤ 10*D H v := by
    rw [show D H v = _ from restrict_degree G S v]
    exact h v v.property
  have r (v : S) : 1024*(D H v:ℝ) ≤ X^2 := by
    rw [← s,show D H v = _ from restrict_degree G S v]
    exact_mod_cast (Nat.mul_le_mul_left 1024 (into_degree G v S)).trans (hi v (b v.property))
  have t := middle (G := H) (fun i => no (i.trans e)) hx hy y a l r
  rw [Fintype.card_coe] at t
  rw [restrict_volume G S] at c
  have m : (#S:ℝ) ≤ #U := by exact_mod_cast card_le_card b
  dsimp [H] at t
  linarith only [c,t,mul_le_mul_of_nonneg_right m y]

#print axioms delete_bound
#print axioms prune
#print axioms light_set
end Bounds766.EdgeCube
