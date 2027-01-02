import ErdosGraph3.StarRowsDegree

/-!
# A uniform half-column improvement to the rectangle bound

For d < q and n ≤ q² use the new construction when
2n ≥ d(2q−1). Its possible saving compared with dq ≤ n
is ⌊d/2⌋ vertices. We revert to the column construction
when the desired order exceeds q².
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

variable {q d n N r k m : ℕ}

theorem witness (h : IsPrimePow q) (l : d < q)
    (a : d*(2*q-1) ≤ 2*n) (b : n ≤ q^2) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n+d ∧ Thin G ∧ ∀ x, d ≤ G.degree x := by
  by_cases k : d*q ≤ n
  · exact Plane.witness h k b
  have p : d*q+d ≤ q^2 := by
    nlinarith [Nat.mul_le_mul_right q (show d+1 ≤ q by omega)]
  have z : d*(2*q-1)+d = 2*(d*q) := by
    rw [← Nat.mul_succ,show (2*q-1).succ = 2*q by omega]
    ring
  obtain ⟨K,I,J,u⟩ := Bounds572.field_of_size h
  obtain ⟨P,e,f,g⟩ := construct (N := n+d) (r := (d+1)/2) u l (.inl (by omega))
    (by omega) (by omega)
  exact ⟨P,inferInstance,points P,inferInstance,by rw [Fintype.card_coe,e],f,g⟩

theorem lower (h : IsPrimePow q) (l : d < q) (a : d*(2*q-1) ≤ 2*n) (b : n ≤ q^2) :
    n+d+1 ≤ ramsey n := by
  obtain ⟨V,I,G,J,i,j,k⟩ := witness h l a b
  exact ramsey_lower i j k

theorem floor_bound (h : IsPrimePow q) (b : n ≤ q^2) :
    n + min (q-1) (2*n/(2*q-1)) + 1 ≤ ramsey n := by
  have := h.two_le
  apply lower h (by omega) _ b
  exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)

theorem threshold (h : IsPrimePow q) (l : d < q) (i : 0 < N)
    (a : d*(2*q+1) ≤ 2*N) (b : N ≤ q^2+d) : d+1 ≤ force4 N := by
  have z : d*(2*q+1) = d*(2*q-1)+2*d := by
    rw [show 2*q+1 = (2*q-1)+2 by omega,Nat.mul_add d _ 2,Nat.mul_comm d 2]
  obtain ⟨V,I,G,J,e,g,f⟩ := witness (n := N-d) h l (by omega) (by omega)
  exact force4_lower (e.trans (by omega)) i g f
#print axioms witness
#print axioms lower
#print axioms floor_bound
#print axioms threshold
end Bounds552.Rows
