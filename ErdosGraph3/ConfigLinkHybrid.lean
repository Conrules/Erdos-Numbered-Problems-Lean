import ErdosGraph3.ConfigLinkLossless

/-!
# A finite reduction to triples without a multiplicative loss

Compare Proposition 1.2 in Conlon, Gishboliner, Levanzov and
Shapira, arXiv:1912.08834. In the range n ≥ (r−t)s+t+d,
the factor binom(r−t+2,3)(s−1)+1 is unnecessary. In addition
the triple system can be taken on n−(t−2) vertices. We allow
the offset d to be zero as well.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


theorem hybrid (q : 2 ≤ u) (i : u ≤ v) (p : 0 < s)
    (j : d*s+v+t ≤ k) (m : k ≤ n) :
    (d+u+t).choose t * ex n (d+u+t) k s ≤ n.choose t * ex (n-t) u v s := by
  have w : d*s+v ≤ n-t := by omega
  have l := choose p w (d+u) t
  rw [Nat.sub_add_cancel (by omega : t ≤ n)] at l
  exact (Nat.mul_le_mul_left _ (ex_mono j m p)).trans
    (l.trans (Nat.mul_le_mul_left _ (lossless q i w)))

lemma triple_parameters (a : 2 ≤ t) (b : t < r) (s d : ℕ) :
    (r-t-1)+3+(t-2) = r ∧
    (r-t-1)*s+(s+2+d)+(t-2) = (r-t)*s+t+d := by
  have h : (r-t-1)*s+s = (r-t)*s := by
    rw [← Nat.succ_mul,show (r-t-1).succ = r-t by omega]
  omega

theorem triples_finite (a : 2 ≤ t) (b : t < r) (p : 0 < s)
    (j : (r-t)*s+t+d ≤ k) (m : k ≤ n) :
    r.choose (t-2) * ex n r k s ≤
      n.choose (t-2) * ex (n-(t-2)) 3 (s+2+d) s := by
  obtain ⟨z,c⟩ := triple_parameters a b s d
  have x := hybrid (by decide : 2 ≤ 3) (by omega : 3 ≤ s+2+d) p (c.le.trans j) m
  rwa [z] at x

theorem triples_same_order (a : 2 ≤ t) (b : t < r) (p : 0 < s)
    (j : (r-t)*s+t+d ≤ k) (m : k ≤ n) :
    r.choose (t-2) * ex n r k s ≤ n.choose (t-2) * ex n 3 (s+2+d) s := by
  have h := (triple_parameters a b s d).2
  exact (triples_finite a b p j m).trans
    (Nat.mul_le_mul_left _ (host p (by omega) (Nat.sub_le _ _) _))

#print axioms hybrid
#print axioms triples_finite
#print axioms triples_same_order
end Bounds1157.Links
