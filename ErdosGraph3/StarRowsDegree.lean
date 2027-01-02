import ErdosGraph3.StarRowsPick

/-!
# A range of orders with prescribed minimum degree

In odd characteristic the construction fits between
dq+⌈d/2⌉ and q² vertices. In characteristic two the
lower endpoint can be decreased to dq.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

open Plane
variable {K : Type} [Field K] [Fintype K] {n m k q d N r : ℕ} {A S : Finset K} {P : Finset (Point K)}

def points (P : Finset (Point K)) : SimpleGraph P :=
  (graph K).comap fun z => Sum.inl z.val

omit [Fintype K] in
lemma thin_points (P : Finset (Point K)) : Thin (points P) := by
  intro x y a b ne i j k l
  exact Subtype.ext (Sum.inl.inj
    (thin K (fun e => ne (Subtype.ext (Sum.inl.inj e))) i j k l))

theorem degree (c : Covers A S) (b : core A S ⊆ P) (x : P) :
    #A ≤ (points P).degree x := by
  let g : A → (points P).neighborSet x := fun a =>
    ⟨⟨pick x.val a.val,b (pick_mem c _ a.property)⟩,pick_adj c _ a.property⟩
  have t : Function.Injective g := by
    intro i j h
    exact pick_inj c x.val (congrArg Subtype.val (congrArg Subtype.val h))
  simpa only [Fintype.card_coe,card_neighborSet_eq_degree] using
    Fintype.card_le_of_injective g t

theorem construct (u : Fintype.card K = q) (a : d < q) (e : d ≤ 2*r ∨ (2:K) = 0)
    (b : d*q+r ≤ N) (v : N ≤ q^2) :
    ∃ P : Finset (Point K), #P = N ∧ Thin (points P) ∧ ∀ x, d ≤ (points P).degree x := by
  obtain ⟨A,S,c,i,j⟩ := choose_columns (a.trans_eq u.symm) e
  have m : #(core A S) ≤ N := by
    calc
      _ ≤ #(A ×ˢ (univ : Finset K)) + #S :=
        (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
      _ ≤ N := by rw [card_product,i,card_univ,u]; omega
  have n : N ≤ #(univ : Finset (Point K)) := by
    rw [card_univ,Fintype.card_prod,u,← sq]
    exact v
  obtain ⟨T,t,_,f⟩ := exists_subsuperset_card_eq (subset_univ _) m n
  exact ⟨T,f,thin_points _,fun x => i ▸ degree c t x⟩
#print axioms thin_points
#print axioms degree
#print axioms construct
end Bounds552.Rows
