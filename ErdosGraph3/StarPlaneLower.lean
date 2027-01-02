import ErdosGraph3.StarPlaneRectangle
import ErdosGraph3.EvenScaleGoal

/-!
# A finite Ramsey bound between consecutive prime powers

For each prime power q, arbitrary n ≤ q² and d with dq ≤ n,
the construction gives n+d vertices of minimum degree d.
This also gives a lower bound for the four-cycle threshold.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

variable {n N q d : ℕ}

lemma within (h : IsPrimePow q) (a : d*q ≤ n) (b : n ≤ q^2) : d ≤ q := by
  have u := h.two_le
  rw [sq] at b
  exact Nat.le_of_mul_le_mul_right (a.trans b) (by omega)

theorem witness (h : IsPrimePow q) (a : d*q ≤ n) (b : n ≤ q^2) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n+d ∧ Thin G ∧ ∀ x, d ≤ G.degree x := by
  obtain ⟨K,I,J,t⟩ := Bounds572.field_of_size h
  obtain ⟨A,P,r,s,l⟩ := rectangle t (within h a b) a b
  refine ⟨↥(P.disjSum A),inferInstance,restrict (P.disjSum A),inferInstance,?_,
    thin_restrict _,fun x => r ▸ degree l x⟩
  rw [Fintype.card_coe,card_disjSum,s,r]

theorem lower (h : IsPrimePow q) (a : d*q ≤ n) (b : n ≤ q^2) :
    n+d+1 ≤ ramsey n := by
  obtain ⟨V,I,G,J,i,j,k⟩ := witness h a b
  exact ramsey_lower i j k

theorem prime_power (h : IsPrimePow q) (b : n ≤ q^2) :
    n + n/q + 1 ≤ ramsey n :=
  lower h (Nat.div_mul_le_self _ _) b

theorem threshold (h : IsPrimePow q) (a : d*(q+1) ≤ N) (b : N ≤ q^2+d) (l : 1 ≤ N) :
    d+1 ≤ force4 N := by
  rw [Nat.mul_add,Nat.mul_one] at a
  obtain ⟨V,I,G,J,i,j,k⟩ := witness (d := d) (n := N-d) h (by omega) (by omega)
  exact force4_lower (i.trans (by omega)) l j k
#print axioms witness
#print axioms lower
#print axioms prime_power
#print axioms threshold
end Bounds552.Plane
