import ErdosGraph3.SkewDensityBase

/-!
# The two colour counts

Count each ordered pair of distinct vertices once, in one of
the two colours.
-/

noncomputable section
namespace Bounds563
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

lemma near_compl (G : SimpleGraph V) (h : x ∈ S) :
    #(near G x S) + #(near Gᶜ x S) + 1 = #S := by
  have w : Disjoint (near G x S) (near Gᶜ x S) :=
    Finset.disjoint_left.mpr fun _ i j => (mem_near.mp j).2.2 (mem_near.mp i).2
  have e : near G x S ∪ near Gᶜ x S = S.erase x := by
    ext y
    simp only [mem_union,mem_near,compl_adj,mem_erase]
    by_cases l : G.Adj x y
    · simp [l,l.ne.symm]
    simp [l,ne_comm,and_comm]
  rw [←card_union_of_disjoint w,e,card_erase_add_one h]

lemma mass_compl (G : SimpleGraph V) (S : Finset V) :
    mass G S + mass Gᶜ S = (#S:ℝ) * (#S-1) := by
  have f (x : V) (i : x ∈ S) :
      (#(near G x S):ℝ) + #(near Gᶜ x S) = #S-1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast near_compl G i
  rw [mass,mass,arcs,arcs,←sum_add_distrib,sum_congr rfl f,sum_const,nsmul_eq_mul]

theorem balanced_iff (G : SimpleGraph V) (m : ℕ) (α : ℝ) :
    balanced G m α ↔ ∀ S : Finset V, m ≤ #S →
      α * (#S:ℝ) * (#S-1) < mass G S ∧ mass G S < (1-α) * (#S:ℝ) * (#S-1) := by
  unfold balanced
  refine forall_congr' fun S => imp_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro l <;> linarith only [l,mass_compl G S]
#print axioms near_compl
#print axioms mass_compl
#print axioms balanced_iff
end Bounds563
