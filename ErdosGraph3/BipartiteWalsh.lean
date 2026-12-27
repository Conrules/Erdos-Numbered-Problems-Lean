import ErdosGraph3.BipartiteThreshold
import ErdosGraph3.BipartiteRange

/-!
# Families of Ramsey lower bounds from symmetric Hadamard matrices

Let r be the order of a symmetric real Hadamard sign matrix.
For an odd prime p, a≥1 and b≥0, put k=p^a and t=r p^b.
When p^(a+b) ≥ 9·4^(r−1), we prove R_k(K(2,t+1)) ≥ t k²+1.
The effective test using reserve is often sharper. In particular
r may be ANY power of two by Sylvester doubling.
-/

namespace Bounds558.Signs
open Finset

variable {I : Type} [Fintype I] {S : I → I → ℤ}

def double (S : I → I → ℤ) : I ⊕ I → I ⊕ I → ℤ
  | .inl i,.inl j => S i j
  | .inl i,.inr j => S i j
  | .inr i,.inl j => S i j
  | .inr i,.inr j => -S i j

theorem Pattern.double (p : Pattern S) : Pattern (Signs.double S) := by
  constructor
  · rintro (i|i) (j|j) <;> simp only [Signs.double] <;>
      rcases p.sign i j with e|e <;> simp [e]
  · rintro (i|i) (j|j) <;> simp only [Signs.double,p.symm i j]
  · rintro (i|i) (j|j) e <;> rw [Fintype.sum_sum_type] <;>
      simp only [Signs.double,neg_mul,mul_neg,neg_neg,sum_neg_distrib]
    · rw [p.cancel i j (fun x => e (congrArg Sum.inl x)),add_zero]
    · rw [add_neg_cancel]
    · rw [add_neg_cancel]
    · rw [p.cancel i j (fun x => e (congrArg Sum.inr x)),add_zero]

def Order (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → I → ℤ), Fintype.card I = r ∧ Pattern S

theorem walsh (d : ℕ) : Order (2^d) := by
  induction d with
  | zero =>
    refine ⟨Unit,_,fun _ _ => 1,by simp,fun _ _ => Or.inl rfl,fun _ _ => rfl,?_⟩
    intro i j n
    exact (n (Subsingleton.elim _ _)).elim
  | succ d ih =>
    obtain ⟨I,_,S,n,p⟩ := ih
    exact ⟨I ⊕ I,_,_,by rw [Fintype.card_sum,n,pow_succ,mul_two],p.double⟩

open scoped Classical
variable {p a b r t k N : ℕ}

theorem Order.projected [Fact p.Prime] (h : Order r) (odd : 2 < p) (ha : a ≠ 0)
    (enough : 2*reserve (p^(a+b)) r + 1 ≤ p^(a+b)) :
    Design (Vec p a) (r*p^b) := by
  let K := GaloisField p (a+b)
  let : Fintype K := Fintype.ofFinite K
  have n : Fintype.card K = p^(a+b) := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p _ (by omega : a+b ≠ 0)]
  have hc : ringChar K ≠ 2 := by
    rw [ringChar.eq K p]
    omega
  obtain ⟨I,_,S,c,u⟩ := h
  have d := (u.effective hc (by rw [n,c]; exact enough)).project (split p a b ha)
  rwa [c,vec_size] at d

theorem Order.lower (h : Order r) (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (hk : k = p^a) (ht : t = r*p^b)
    (enough : 2*reserve (p^(a+b)) r+1 ≤ p^(a+b)) (f : Forces k 2 (t+1) N) :
    t*k^2+1 ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  subst k t
  exact (h.projected odd ha enough).bound (vec_size p a) f

theorem Order.interval (h : Order r) (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (hk : k = p^a) (ht : t = r*p^b)
    (enough : 2*reserve (p^(a+b)) r+1 ≤ p^(a+b)) (pos : 1 ≤ t) (small : t < k) :
    Bracket k (t+1) (t*k^2+1) (t*k^2+k) := by
  have q : 3 ≤ k := by
    rw [hk]
    exact le_trans odd (Nat.le_self_pow ha p)
  exact bracket (h.lower hp odd ha hk ht enough) (upper_all q pos small)

theorem power_lower (d : ℕ) (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (hk : k = p^a) (ht : t = 2^d*p^b)
    (big : 9*4^(2^d-1) ≤ p^(a+b)) (f : Forces k 2 (t+1) N) : t*k^2+1 ≤ N :=
  (walsh d).lower hp odd ha hk ht (sufficient big) f

theorem power_range (d : ℕ) (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (hk : k = p^a) (ht : t = 2^d*p^b)
    (big : 9*4^(2^d-1) ≤ p^(a+b)) (small : t < k) :
    Bracket k (t+1) (t*k^2+1) (t*k^2+k) := by
  have pos : 1 ≤ t := by rw [ht]; have := hp.pos; exact Nat.succ_le_of_lt (by positivity)
  exact (walsh d).interval hp odd ha hk ht (sufficient big) pos small

theorem example337 : Bracket 337 5 454277 454613 :=
  (walsh 2).interval (p := 337) (a := 1) (b := 0) (t := 4)
    (by decide +kernel) (by decide) (by decide) rfl rfl (by decide +kernel) (by decide) (by decide)

theorem example81 : Bracket 81 37 236197 236277 :=
  power_range (p := 3) (a := 4) (b := 2) (t := 36) 2 (by decide) (by decide)
    (by decide) rfl rfl (by decide) (by decide)

#print axioms walsh
#print axioms Order.lower
#print axioms power_lower
#print axioms power_range
#print axioms example337
#print axioms example81
end Bounds558.Signs
