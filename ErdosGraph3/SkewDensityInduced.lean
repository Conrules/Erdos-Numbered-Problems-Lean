import ErdosGraph3.SkewDensityComplement

/-!
# Equivalence with induced edge counts

The strict lower and upper tests here agree with the formulation
of Erdős 563 in Formal Conjectures.
-/

noncomputable section
namespace Bounds563
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

lemma degree (G : SimpleGraph V) (S : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x = #(near G x.val S) := by
  rw [←card_neighborFinset_eq_degree]
  apply card_bij (fun y _ => y.val)
  · intro y i
    exact mem_near.mpr ⟨y.property,((G.induce (S : Set V)).mem_neighborFinset _ _).mp i⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  intro y i
  obtain ⟨a,b⟩ := mem_near.mp i
  exact ⟨⟨y,a⟩,((G.induce (S : Set V)).mem_neighborFinset _ _).mpr b,rfl⟩

theorem mass_eq (G : SimpleGraph V) (S : Finset V) :
    mass G S = 2 * (#(G.induce (S : Set V)).edgeFinset:ℝ) := by
  have h := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  have f : (∑ x ∈ S, #(near G x S)) = 2 * #(G.induce (S : Set V)).edgeFinset := by
    rw [←h,←sum_attach S (fun x => #(near G x S))]
    exact sum_congr rfl fun i _ => (degree G S i).symm
  unfold mass arcs
  exact_mod_cast f

def balancedSubsets (G : SimpleGraph V) (m : ℕ) (α : ℝ) :=
  ∀ S : Finset V, m ≤ #S →
    α * ((#S).choose 2:ℝ) < (#(G.induce (S : Set V)).edgeFinset:ℝ) ∧
    (#(G.induce (S : Set V)).edgeFinset:ℝ) < (1-α) * ((#S).choose 2:ℝ)

theorem induced_iff (G : SimpleGraph V) (m : ℕ) (α : ℝ) :
    balanced G m α ↔ balancedSubsets G m α := by
  rw [balanced_iff,balancedSubsets]
  refine forall_congr' fun S => imp_congr_right fun _ => ?_
  rw [mass_eq,Nat.cast_choose_two]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
#print axioms degree
#print axioms mass_eq
#print axioms induced_iff
end Bounds563
