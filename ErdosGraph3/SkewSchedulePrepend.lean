import ErdosGraph3.SkewScheduleList

/-!
# Adding one group to the front

The cross contribution of the first group is proportional
to the number of vertices still to be chosen.
-/

noncomputable section
namespace Bounds563.Plan
open Finset SimpleGraph Real Filter Bounds563 Bounds563.Select
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℕ}

lemma upper (G : SimpleGraph V) (S : Finset V) : mass G S ≤ (#S:ℝ) * (#S-1) := by
  rw [←mass_compl]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)

lemma cross (e : ∀ x ∈ B, #(near G x A) ≤ w) :
    arcs G B A ≤ (w:ℝ)*#B := by
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun x i => Nat.cast_le.mpr (e x i)

theorem prepend (a : A ⊆ S) (c : #A = t) (b : B ⊆ S) (d : Disjoint A B)
    (e : ∀ x ∈ B, #(near G x A) ≤ w) (j : success G B t L) :
    success G S t (w::L) := by
  obtain ⟨X,u,f,v⟩ := j
  have l := d.mono_right u
  refine ⟨A ∪ X,union_subset a (u.trans b),?_,?_⟩
  · rw [card_union_of_disjoint l,c,f]
    rw [order,order,List.length_cons,add_mul,one_mul,add_comm]
  have q := cross (G := G) (B := X) fun x i => e x (u i)
  have i := upper G A
  rw [f] at q
  rw [c] at i
  rw [mass_add _ l,error]
  linarith only [v,q,i]
#print axioms upper
#print axioms cross
#print axioms prepend
end Bounds563.Plan
