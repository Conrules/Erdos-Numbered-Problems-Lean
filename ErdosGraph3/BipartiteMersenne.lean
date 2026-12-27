import ErdosGraph3.BipartiteNeighbor

/-!
# Consecutive parameters in problem 558

If q is a prime power with q−1 prime then
(q−1)q²+1 ≤ R_q(K(2,q)) ≤ (q−1)q²+q.
This includes q=4,8,32,128, etc., without any assertion
that there are infinitely many Mersenne primes. Projection
also gives lower bounds with fewer colours.
-/

noncomputable section
namespace Bounds558.Neighbor
open Finset
open scoped Classical
open Multiplicative

variable {K F I : Type} [Field K] [Field F]

variable {p q a b t N : ℕ}

theorem design (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (sz : Fintype.card K = q) (prime : (q-1).Prime) : Design K (q-1) := by
  have : Fact (q-1).Prime := ⟨prime⟩
  have n : Fintype.card Kˣ = q-1 := by rw [Fintype.card_units,sz]
  have h : Nat.card (Multiplicative (ZMod (q-1))) = q-1 := by
    rw [Nat.card_congr ofAdd.symm,Nat.card_eq_fintype_card,ZMod.card]
  let e : Multiplicative (ZMod (q-1)) ≃* Kˣ :=
    mulEquivOfPrimeCardEq h (by rw [Nat.card_eq_fintype_card,n])
  have c : Fintype.card (Option (ZMod (q-1))) = Fintype.card K := by
    rw [Fintype.card_option,ZMod.card,sz]
    have := prime.two_le
    omega
  have w := table e c
  rw [n] at w
  exact ⟨Option (ZMod (q-1)) × Kˣ,_,_,by rw [Fintype.card_prod,c,n,mul_comm],w⟩

theorem lower (hp : p.Prime) (ha : a ≠ 0)
    (size : q = p^a) (prime : (q-1).Prime) (h : Forces q 2 q N) :
    (q-1)*q^2+1 ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p a
  let : Fintype L := Fintype.ofFinite L
  have sz : Fintype.card L = q := by
    rw [← Nat.card_eq_fintype_card,size,GaloisField.card p a ha]
  apply (design L sz prime).bound sz
  rw [Nat.sub_add_cancel (by have := prime.two_le; omega : 1 ≤ q)]
  exact h

theorem projected (hp : p.Prime) (ha : a ≠ 0) (prime : (p^(a+b)-1).Prime)
    (eq : t = (p^(a+b)-1)*p^b) (h : Forces (p^a) 2 (t+1) N) :
    t*(p^a)^2+1 ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p (a+b)
  let : Fintype L := Fintype.ofFinite L
  have sz : Fintype.card L = p^(a+b) := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p _ (by omega : a+b ≠ 0)]
  have d := (design L sz prime).project (split p a b ha)
  rw [vec_size,← eq] at d
  exact d.bound (vec_size p a) h

theorem interval (hp : p.Prime) (ha : a ≠ 0) (size : q = p^a)
    (prime : (q-1).Prime) : Bracket q q ((q-1)*q^2+1) ((q-1)*q^2+q) := by
  have := prime.two_le
  refine bracket (lower hp ha size prime) ?_
  have f := upper_all (k := q) (t := q-1) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at f
  exact f

theorem four : Bracket 4 4 49 52 :=
  interval (a := 2) (by decide : Nat.Prime 2) (by decide) rfl (by decide)

theorem eight : Bracket 8 8 449 456 :=
  interval (a := 3) (by decide : Nat.Prime 2) (by decide) rfl (by decide)

theorem thirtytwo : Bracket 32 32 31745 31776 :=
  interval (a := 5) (by decide : Nat.Prime 2) (by decide) rfl (by decide)

theorem four_fifteen (h : Forces 4 2 15 N) : 225 ≤ N :=
  projected (a := 2) (b := 1) (by decide : Nat.Prime 2) (by decide) (by decide) rfl h

#print axioms design
#print axioms projected
#print axioms interval
#print axioms four
#print axioms eight
#print axioms thirtytwo
#print axioms four_fifteen
end Bounds558.Neighbor
