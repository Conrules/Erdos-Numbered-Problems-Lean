import ErdosGraph3.SevenCosetObstruction

/-!
# A field of characteristic three for ten edges

At order 3q² use the quotient of a field of order 3q by its
prime subfield. A second, K₃,₃-free graph handles the patterns
excluded by the hypothesis of the rectangle obstruction.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open Bounds766.Brown
open scoped ENat
variable {n m k q s : ℕ}

def mass (q : ℕ) := 3*q^2*(3*q-1)/2

lemma mass_sq (v : 3*q^2 ≤ n) : (mass q)^2 ≤ n^3 := by
  have p : 2*mass q ≤ 9*q^3 := by
    have t := Nat.mul_le_mul_left (3*q^2) (show 3*q-1 ≤ 3*q by omega)
    unfold mass
    rw [show 9*q^3 = 3*q^2*(3*q) by ring]
    omega
  apply le_trans _ (Nat.pow_le_pow_left v 3)
  linarith only [Nat.pow_le_pow_left p 2,Nat.zero_le (q^6)]

theorem three_host {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (u : Fintype.card F = 3*q) (v : 3*q^2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), PairCap G 3 ∧ Closed G ∧ mass q ≤ G.edgeSet.ncard := by
  have two : (2:F) ≠ 0 := by
    rw [Ne,← Nat.cast_two,CharP.cast_eq_zero_iff F 3]
    decide
  have p := reduce_cap 3 F
  have h := polar_closed (reduce 3 F) two (reduce_ker 3 F)
  have w := quotient_card 3 F u
  obtain ⟨G,a,b,c⟩ := padded p h (n := n) (by
    rw [Fintype.card_prod,u,w,mul_assoc,← sq]
    exact v)
  have l := polar_size (reduce 3 F)
  rw [u,w,mul_assoc 3 q q,← sq] at l
  exact ⟨G,a,b,by rw [c]; unfold mass; omega⟩

theorem auxiliary (size : 8*4096^3 ≤ n) (p : k^2 ≤ n^3) :
    k ≤ n^2/4 ∧ ∃ G : SimpleGraph (Fin n), No33 G ∧ k ≤ G.edgeSet.ncard := by
  obtain ⟨m,h,v,t,u⟩ := scale ((by decide : 8*100^3 ≤ 8*4096^3).trans size)
  have f : 4096 ≤ m := by
    by_contra! bad
    exact t.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show m+1 ≤ 4096 by omega) 3)).trans size)
  constructor
  · have l := Nat.mul_le_mul_right (n^3) (show 16 ≤ n by omega)
    have r : (4*k)^2 ≤ (n^2)^2 := by linarith only [p,l]
    have : 4*k ≤ n^2 := by
      by_contra! bad
      exact r.not_gt (Nat.pow_lt_pow_left bad (by decide))
    omega
  obtain ⟨r,prime,g,b⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have a : r^3 ≤ n := (Nat.pow_le_pow_left b 3).trans
    ((show (2*m)^3 = 8*m^3 by ring).le.trans v)
  obtain ⟨G,c,e⟩ := host prime (by omega) a
  have d : (2*k)^2 ≤ (m^5)^2 := by
    linarith only [p,Nat.pow_le_pow_left u 3,Nat.mul_le_mul_right (m^9) f,Nat.zero_le (m^9)]
  have j : 2*k ≤ m^5 := by
      by_contra! bad
      exact d.not_gt (Nat.pow_lt_pow_left bad (by decide))
  have y : m^5 ≤ r^4*(r-1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left g.le 4) (by omega)
  exact ⟨G,c,by omega⟩

theorem three_lower (size : 8*4096^3 ≤ n) (v : 3*q^2 ≤ n) (power : 3^s = q) :
    (mass q:ℕ∞) ≤ minExtremalNumber n 7 10 := by
  let F := GaloisField 3 (s+1)
  let _ : Fintype F := Fintype.ofFinite F
  have u : Fintype.card F = 3*q := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 3 _ (by omega : s+1 ≠ 0),pow_succ',power]
  obtain ⟨J,t,c,e⟩ := three_host u v
  obtain ⟨z,G,p,h⟩ := auxiliary size (mass_sq v)
  apply all_patterns
  intro H eq
  by_contra! bad
  have f : H ⊑ G := by
    by_contra r
    exact bad.not_ge (h.trans (free_le r))
  have k := ten_obstruction (Fintype.card_fin 7) (FieldGraph.bipartite_of_fit
    (bad.trans_le z)) (p.of_copy f) eq.ge t c
  exact bad.not_ge (e.trans (free_le k))

#print axioms mass_sq
#print axioms three_host
#print axioms auxiliary
#print axioms three_lower
end Bounds766.CosetGraph
