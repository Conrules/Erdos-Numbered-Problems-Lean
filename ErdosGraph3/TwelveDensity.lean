import ErdosGraph3.TwelveStability
import ErdosGraph3.TwelveScale
import ErdosGraph3.TwelveLinear

/-!
# Higher rainbow multiplicity under a lower density hypothesis

Let R count unlabelled rainbow copies of K(3,4) in a balanced
12-colouring of K(12d+1). Use disjoint groups of total shortage
at most d/2, with colour L(i,j) at density at least 1/m on
disjoint subsets of the corresponding groups, even when i=j.
For fixed positive integers m and a, above an explicit threshold,

  R/d⁶ ≥ 110 + 1/42³ − 1/a.

The tests are for subsets of size at least m*(floor(d/F)+1),
with F given by factor m. The initial groups need not partition
the vertices. This refines the local lower estimate in §5 of
Javi Lopez, "Avoiding rainbow K₄,₅ and counting rainbow K₃,₄".
https://github.com/Javilop/erdos-811-bicliques/tree/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity

The existence question without the density assumption stays open
for this approach.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d m B a : ℕ}


variable [Nonempty V]

def densityThreshold (m a : ℕ) :=
  let M := allowance 111 (factor m)
  max (10*factor m) (max M (linearThreshold (27*M) a))

theorem density_stability (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (ht : 2*shortage U d ≤ d)
    (hm : 0 < m) (hd : 10*factor m ≤ d) (h : Spread c U m (testSize m d))
    (hr : number c ≤ B*d^6) :
    ∃ τ : V → I, (∀ i, #(group τ i) ≤ 2*d+allowance B (factor m)) ∧
      #(errors c τ) ≤ 27*allowance B (factor m)*d := by
  obtain ⟨hs,hq,hg⟩ := scale hm hd
  exact h.stable hc hu ht hs hq hg (unit_bounds m d).1 hr

theorem density_lower (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (ht : 2*shortage U d ≤ d)
    (hm : 0 < m) (ha : 0 < a) (hd : densityThreshold m a ≤ d)
    (h : Spread c U m (testSize m d)) :
    (110*42^3+1)*a*d^6 ≤ 42^3*(a*number c + d^6) := by
  by_cases hr : number c ≤ 111*d^6
  · obtain ⟨h₀,h₁,h₂⟩ := (max_le_iff.mp hd).imp_right max_le_iff.mp
    obtain ⟨τ,hg,he⟩ := density_stability hc hu ht hm h₀ h hr
    exact linear_lower hc ha h₂ (fun i => by have := hg i; omega) he
  push Not at hr
  linarith only [Nat.mul_le_mul_left a hr.le,Nat.zero_le (a*d^6),Nat.zero_le (d^6)]

theorem density_strict (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (ht : 2*shortage U d ≤ d)
    (hm : 0 < m) (hd : densityThreshold m (42^3+1) ≤ d)
    (h : Spread c U m (testSize m d)) :
    110*d^6 < number c := by
  have hh := density_lower hc hu ht hm (by decide : 0 < 42^3+1) hd h
  have hp : 0 < d := by
    have := (max_le_iff.mp hd).1
    have := factor_lower m
    omega
  linarith only [hh,Nat.pow_pos hp (n := 6)]

#print axioms density_stability
#print axioms density_lower
#print axioms density_strict
end Bounds811.Twelve
