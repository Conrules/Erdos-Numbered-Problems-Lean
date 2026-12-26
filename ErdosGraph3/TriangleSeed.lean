import ErdosGraph3.TriangleMyc
import ErdosGraph3.TriangleExpand

/-!
# Numerical parameters for iterating triangle-free constructions

A seed records the order v, number of edges e, and sizes p and q
of two disjoint independent sets in a graph with no proper
k-colouring. The order required for balancing is exact for the
given sizes, even when the two sets are very different.
-/

namespace Bounds1011
open SimpleGraph

def Seed (k v e p q : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
    (P Q : V → Prop) (_ : DecidablePred P) (_ : DecidablePred Q),
    Tri G ∧ Needs G k ∧ (∀ i j, P i → P j → G.Adj i j → False) ∧
      (∀ i j, Q i → Q j → G.Adj i j → False) ∧ (∀ i, P i → Q i → False) ∧
      Fintype.card V = v ∧ darts G = 2*e ∧ size P = p ∧ size Q = q

namespace Seed

variable {k v e p q n m : ℕ}

theorem lift (h : Seed k v e p q) : Seed (k+1) (2*v+1) (3*e+v) v (p+1) := by
  obtain ⟨V,ft,G,dg,P,Q,dp,dq,ht,hc,hp,_,_,hv,he,hP,_⟩ := h
  refine ⟨Myc.Nodes V, inferInstance, Myc.graph G, inferInstance, Myc.copies, Myc.side P,
    inferInstance, inferInstance, Myc.free G ht, Myc.needs G hc, Myc.right G,
    Myc.left G P hp, fun i hi hj => Myc.disj P i hj hi, ?_, ?_, ?_, ?_⟩
  · rw [Myc.order,hv]
  · rw [Myc.count,he,hv]
    ring
  · rw [Myc.size_right,hv]
  · rw [Myc.size_left,hP]

theorem lower (h : Seed k v e p q) (a b : ℕ) (hn : v+a+b = n)
    (hm : m ∈ thresholds (k+1) n) : e + a*q + b*p + a*b < m := by
  obtain ⟨V,ft,G,dg,P,Q,dp,dq,ht,hc,hp,hq,hd,hv,he,hP,hQ⟩ := h
  exact Expand.lower G P Q a b ht hc hp hq hd (by rw [hv,hn]) he hP hQ hm

theorem linear (h : Seed k v e p q) (hn : v ≤ n)
    (hm : m ∈ thresholds (k+1) n) : e + (n-v)*p < m := by
  simpa using h.lower 0 (n-v) (by omega : v+0+(n-v)=n) hm

theorem balanced (h : Seed k v e p q) {s : ℕ} (hs : s+p+q = v)
    (hp : s+2*p ≤ n+1) (hq : s+2*q ≤ n)
    (hm : m ∈ thresholds (k+1) n) : (n-s)^2/4 + e < m + p*q := by
  obtain ⟨a,b,ha,hb,hv⟩ : ∃ a b : ℕ, p+a = (n-s+1)/2 ∧ q+b = (n-s)/2 ∧ v+a+b=n :=
    ⟨(n-s+1)/2-p,(n-s)/2-q,by omega⟩
  have he := h.lower a b hv hm
  have hprod : (n-s)^2/4 = (p+a)*(q+b) := by
    have hx : n-s = 2*(q+b) ∧ p+a = q+b ∨
        n-s = 2*(q+b)+1 ∧ p+a = q+b+1 := by omega
    rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> ring_nf <;> omega
  rw [hprod]
  ring_nf at he ⊢
  omega

end Seed

#print axioms Seed.balanced
#print axioms Seed.lift
end Bounds1011
