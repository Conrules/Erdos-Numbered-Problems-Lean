import ErdosGraph3.ForcingGrowthLift

/-!
# Lower bounds for the variable forcing number

Use the double cover of a polarity graph when every bipartite
candidate contains C₄, and the double cover of Brown's graph
when every bipartite candidate contains K₃,₃. These bounds
hold for the maximum avoiding edge count, one below forcing.
-/

noncomputable section
namespace Bounds766.Growth
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open scoped Classical

variable {n k m p l a b t s : ℕ}
open scoped ENat

open Bounds766.CosetGraph

theorem pair_host (hp : p.Prime) (v : 2*p^2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ PairCap G 1 ∧ p^2*(p-1) ≤ G.edgeSet.ncard := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := AddMonoidHom.id (ZMod p)
  have t : PairCap (polar f) 1 := by
    have q := polar_cap f
    simpa [f] using q
  obtain ⟨J,b,h,r⟩ := double_host (P := fun G => PairCap G 1) (polar f)
    (n := n) (by rw [Fintype.card_prod,ZMod.card,← sq]; exact v)
    (fun i => pair_push (lift_pair t) i)
  have d := polar_size f
  rw [ZMod.card,← sq] at d
  exact ⟨J,b,h,d.trans_eq r.symm⟩

theorem triple_host (hp : p.Prime) (lp : 2 < p) (v : 2*p^3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ No33 G ∧ p^4*(p-1) ≤ G.edgeSet.ncard := by
  obtain ⟨G,h,e⟩ := host hp lp (n := p^3) le_rfl
  obtain ⟨J,b,t,r⟩ := double_host (P := No33) G (n := n)
    (by rwa [Fintype.card_fin]) (fun i => (lift_triple h).push i)
  exact ⟨J,b,t,e.trans_eq r.symm⟩

theorem force_pair (hk : 4 ≤ k) (d : k^2+2*k < 8*l) (hp : p.Prime) (v : 2*p^2 ≤ n) :
    p^2*(p-1) < forcingNumber n k l := by
  obtain ⟨G,b,t,e⟩ := pair_host hp v
  by_contra! bad
  obtain ⟨H,h,w⟩ := force_above (bad.trans e) G rfl
  have s := bipartite_pair (pair_of_copy t w) (copy_bipartite b w)
    (show 4 ≤ Fintype.card (Fin k) by simpa using hk)
  rw [Fintype.card_fin,h] at s
  exact d.not_ge s

theorem force_triple (hk : 6 ≤ k) (d : k^2+2*k < 6*l) (hp : p.Prime) (lp : 2 < p)
    (v : 2*p^3 ≤ n) : p^4*(p-1) < forcingNumber n k l := by
  obtain ⟨G,b,t,e⟩ := triple_host hp lp v
  by_contra! bad
  obtain ⟨H,h,w⟩ := force_above (bad.trans e) G rfl
  have s := bipartite_triple (t.of_copy w) (copy_bipartite b w)
    (show 6 ≤ Fintype.card (Fin k) by simpa using hk)
  rw [Fintype.card_fin,h] at s
  exact d.not_ge s

lemma pair_scale (h : 8 ≤ n) :
    ∃ m, 1 ≤ m ∧ 8*m^2 ≤ n ∧ n ≤ 32*m^2 := by
  let m := Nat.sqrt (n/8)
  have t : 1 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have v : m^2 ≤ n/8 := Nat.le_sqrt'.mp le_rfl
  have u : n/8 < (m+1)^2 := by
    by_contra! bad
    have : m+1 ≤ m := Nat.le_sqrt'.mpr bad
    omega
  have r : (m+1)^2 ≤ 4*m^2 := by nlinarith
  exact ⟨m,t,by omega,by omega⟩

theorem from_pair (hk : 4 ≤ k) (d : k^2+2*k < 8*l) (h : 8 ≤ n) :
    n^3 ≤ 32768*(forcingNumber n k l - 1)^2 := by
  obtain ⟨m,t,v,u⟩ := pair_scale h
  obtain ⟨q,p,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have e := force_pair hk d p (n := n)
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b 2)).trans
      ((show 2*(2*m)^2 = 8*m^2 by ring).le.trans v))
  have f : m^3 ≤ q^2*(q-1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left a.le 2) (by omega)
  have g : m^3 ≤ forcingNumber n k l-1 := by omega
  linarith only [Nat.pow_le_pow_left u 3,Nat.pow_le_pow_left g 2]

theorem from_triple (hk : 6 ≤ k) (d : k^2+2*k < 6*l) (h : 16*100^3 ≤ n) :
    n^5 ≤ 2476099*(forcingNumber n k l - 1)^3 := by
  obtain ⟨m,t,v,_,u⟩ := scale (n := n/2) (by omega)
  have w : n ≤ 19*m^3 := by
    have : 1 ≤ m^3 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨q,p,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have r : 2*q^3 ≤ n := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b 3)).trans
    ((show 2*(2*m)^3 = 16*m^3 by ring).le.trans (by omega))
  have e := force_triple hk d p (by omega) r
  have f : m^5 ≤ q^4*(q-1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left a.le 4) (by omega)
  have g : m^5 ≤ forcingNumber n k l-1 := by omega
  linarith only [Nat.pow_le_pow_left w 5,Nat.pow_le_pow_left g 3]

#print axioms pair_host
#print axioms triple_host
#print axioms force_pair
#print axioms force_triple
#print axioms from_pair
#print axioms from_triple
end Bounds766.Growth
