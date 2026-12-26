import ErdosGraph3.BipartiteProjection
import ErdosGraph3.BipartiteOdd

/-!
# Mixed prime factors for the second part of a biclique

Let q = p^a, a > 0. The multiplication table of F_(q p^b)
gives the classical same-prime family t = p^b. If p is odd
and q p^b > 3, project the two-block quadratic table in
place of the multiplication table. This gives the same
inequality R_q(K(2,t+1)) >= t q^2 + 1 with t = 2 p^b.
The exponent b is independent of a.
-/

noncomputable section
namespace Bounds558
open Finset
open scoped Classical

theorem multiplication (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Design K 1 := by
  refine ⟨K,_,(· * ·),(one_mul _).symm,mul_comm,?_⟩
  intro i j ne b
  apply card_le_one.mpr
  intro u hu v hv
  have e := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  rw [← sub_mul,← sub_mul] at e
  exact mul_left_cancel₀ (sub_ne_zero.mpr ne) e

theorem two_blocks (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (two : (2:K) ≠ 0) (sz : 3 < Fintype.card K) : Design K 2 := by
  obtain ⟨a,h⟩ := parameter two sz
  refine ⟨K ⊕ K,_,_,?_,block_table h two⟩
  rw [Fintype.card_sum,two_mul]

abbrev Vec (p a : ℕ) := Fin a → ZMod p

variable {p a b t N : ℕ}

section
variable [Fact p.Prime]

theorem vec_size (p a : ℕ) [Fact p.Prime] : Fintype.card (Vec p a) = p^a := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

def split (p a b : ℕ) [Fact p.Prime] (ha : a ≠ 0) :
    GaloisField p (a+b) ≃+ Vec p a × Vec p b :=
  (LinearEquiv.ofFinrankEq (R := ZMod p) _ _ (by
    rw [GaloisField.finrank p (show a+b ≠ 0 by omega),Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin,Fintype.card_fin])).toAddEquiv

theorem same_design (p b : ℕ) [Fact p.Prime] (ha : a ≠ 0) :
    Design (Vec p a) (p^b) := by
  let F := GaloisField p (a+b)
  let : Fintype F := Fintype.ofFinite F
  have d := (multiplication F).project (split p a b ha)
  rwa [one_mul,vec_size] at d

theorem mixed_design (odd : 2 < p) (ha : a ≠ 0) (large : 3 < p^(a+b)) :
    Design (Vec p a) (2*p^b) := by
  let F := GaloisField p (a+b)
  let : Fintype F := Fintype.ofFinite F
  have sz : 3 < Fintype.card F := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p _ (by omega : a+b ≠ 0)]
    exact large
  have two : (2:F) ≠ 0 := by
    intro e
    have t := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using e)
    exact (not_le.mpr odd) (Nat.le_of_dvd (by decide) t)
  have d := (two_blocks F two sz).project (split p a b ha)
  rwa [vec_size] at d
end

theorem same_bound (hp : p.Prime) (ha : a ≠ 0) (ht : t = p^b)
    (f : Forces (p^a) 2 (t+1) N) : t*(p^a)^2+1 ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  subst t
  exact (same_design p b ha).bound (vec_size p a) f

theorem mixed_bound (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0) (ht : t = 2*p^b)
    (large : 3 < p^(a+b)) (f : Forces (p^a) 2 (t+1) N) :
    t*(p^a)^2+1 ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  subst t
  exact (mixed_design odd ha large).bound (vec_size p a) f

theorem three_seven (f : Forces 3 2 7 N) : 55 ≤ N :=
  mixed_bound (a := 1) (b := 1) (by decide : Nat.Prime 3) (by decide) (by decide)
    (t := 6) rfl (by decide) f

theorem five_eleven (f : Forces 5 2 11 N) : 251 ≤ N :=
  mixed_bound (a := 1) (b := 1) (by decide : Nat.Prime 5) (by decide) (by decide)
    (t := 10) rfl (by decide) f

#print axioms same_bound
#print axioms mixed_bound
#print axioms three_seven
#print axioms five_eleven
end Bounds558
