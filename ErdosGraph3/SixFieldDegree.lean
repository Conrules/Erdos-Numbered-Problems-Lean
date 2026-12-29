import ErdosGraph3.SixFieldCommon

/-!
# Two potential neighbours in each column

Over a field of odd characteristic the signs give distinct
solutions. At most one loop has to be discarded per vertex.
This gives a uniform finite bound for every r.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {F : Type*} [Field F] {r : ℕ}

variable (u : Labels F r) {x y z v : Fin r × F}

def hit (x : Fin r × F) (a : Fin r × Bool) : Fin r × F :=
  (a.1,(if a.2 then u.val x.1*u.val a.1 else -(u.val x.1*u.val a.1)) - x.2)

lemma diff_sign (two : (2:F) ≠ 0) (a b : Fin r) : u.val a*u.val b ≠ -(u.val a*u.val b) := by
  intro h
  have v := (eq_neg_iff_add_eq_zero.mp h)
  rw [← two_mul] at v
  exact mul_ne_zero two (mul_ne_zero (u.nz a) (u.nz b)) v

lemma hit_inj (two : (2:F) ≠ 0) (x : Fin r × F) : Function.Injective (hit u x) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ e
  have h : a = b := congrArg Prod.fst e
  subst b
  have g := diff_sign u two x.1 a
  cases s <;> cases t <;> simp [hit,g,Ne.symm g] at e ⊢

lemma hit_valid (x : Fin r × F) (a : Fin r × Bool) :
    x = hit u x a ∨ (graph u).Adj x (hit u x a) := by
  refine or_iff_not_imp_left.mpr fun n => ⟨n,?_⟩
  rcases a with ⟨i,_|_⟩ <;> simp [hit,add_sub_cancel,mul_pow]

variable [Fintype F]

theorem degree (two : (2:F) ≠ 0) (x : Fin r × F) : 2*r ≤ D (graph u) x + 1 := by
  have sub : univ.image (hit u x) ⊆ insert x (ns (graph u) x) := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact mem_insert.mpr ((hit_valid u x a).imp Eq.symm mem_ns.mpr)
  have b := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ (hit_inj u two x),card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,mul_comm] at b
  exact b

theorem size (two : (2:F) ≠ 0) :
    Fintype.card F * r * (2*r - 1) ≤ 2 * (graph u).edgeSet.ncard := by
  have v : ∑ _x : Fin r × F, (2*r-1) ≤ ∑ x, D (graph u) x :=
    sum_le_sum fun x _ => Nat.sub_le_iff_le_add.mpr (degree u two x)
  rw [total_degree,sum_const,smul_eq_mul,card_univ,Fintype.card_prod,
    Fintype.card_fin,mul_comm r (Fintype.card F)] at v
  exact v

#print axioms hit_inj
#print axioms degree
#print axioms size
end Bounds766.FieldGraph
