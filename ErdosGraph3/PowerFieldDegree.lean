import ErdosGraph3.PowerFieldCommon

/-!
# Counting all t solutions in each column

Over a finite field with t dividing q−1, the t distinct
roots of unity give one solution each. Dropping at most
one loop per vertex gives a uniform finite lower bound.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Polynomial

variable {F : Type*} [Field F] {r t : ℕ}

variable (u : Labels F r t) {x y z v : Fin r × F}

lemma roots_card [Fintype F] (dv : t ∣ Fintype.card F - 1) :
    #(nthRootsFinset t (1:F)) = t := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have h : IsPrimitiveRoot (g:F) (Fintype.card F - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff,IsPrimitiveRoot.iff_orderOf,hg,
      Nat.card_eq_fintype_card,Fintype.card_units]
  obtain ⟨a,ha⟩ := dv
  have z : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [mul_comm] at ha
  exact (h.pow z ha).card_nthRootsFinset

def hit (x : Fin r × F) (a : Fin r × ↥(nthRootsFinset t (1:F))) : Fin r × F :=
  (a.1,u.val x.1*u.val a.1*a.2.val - x.2)

lemma hit_inj (x : Fin r × F) : Function.Injective (hit u x) := by
  rintro ⟨a,s⟩ ⟨b,v⟩ e
  have h : a = b := congrArg Prod.fst e
  subst b
  refine Prod.ext rfl ?_
  change s = v
  apply Subtype.ext
  apply mul_left_cancel₀ (mul_ne_zero (u.nz x.1) (u.nz a))
  exact sub_left_inj.mp (show u.val x.1*u.val a*s.val - x.2 = u.val x.1*u.val a*v.val - x.2
    from congrArg Prod.snd e)

lemma hit_valid (ht : 0 < t) (x : Fin r × F) (a : Fin r × ↥(nthRootsFinset t (1:F))) :
    x = hit u x a ∨ (graph u).Adj x (hit u x a) := by
  refine or_iff_not_imp_left.mpr fun n => ⟨n,?_⟩
  simp only [hit,add_sub_cancel,mul_pow,(mem_nthRootsFinset ht _).mp a.2.property,mul_one]

variable [Fintype F]

theorem degree (ht : 0 < t) (dv : t ∣ Fintype.card F - 1) (x : Fin r × F) : t*r ≤ D (graph u) x + 1 := by
  have sub : univ.image (hit u x) ⊆ insert x (ns (graph u) x) := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact mem_insert.mpr ((hit_valid u ht x a).imp Eq.symm mem_ns.mpr)
  have b := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ (hit_inj u x),card_univ,Fintype.card_prod,
    Fintype.card_coe,roots_card dv,Fintype.card_fin,mul_comm] at b
  exact b

theorem size (ht : 0 < t) (dv : t ∣ Fintype.card F - 1) :
    Fintype.card F * r * (t*r - 1) ≤ 2 * (graph u).edgeSet.ncard := by
  have v : ∑ _x : Fin r × F, (t*r-1) ≤ ∑ x, D (graph u) x :=
    sum_le_sum fun x _ => Nat.sub_le_iff_le_add.mpr (degree u ht dv x)
  rw [total_degree,sum_const,smul_eq_mul,card_univ,Fintype.card_prod,
    Fintype.card_fin,mul_comm r (Fintype.card F)] at v
  exact v

#print axioms roots_card
#print axioms hit_inj
#print axioms degree
#print axioms size
end Bounds766.Powers
