import ErdosGraph3.StarRowsPoles
import ErdosGraph3.StarPlaneUpper

/-!
# A full interval of exact star Ramsey numbers in characteristic two

This range of the classical Parsons formula includes q²−t
for every integer from t=0 to t=q−1. We also obtain the
corresponding values of the degree threshold in Erdős 85.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

variable {q d n N r k m : ℕ}

theorem pole_order (i : k ≠ 0) (u : q = 2^k) (s : 1 ≤ r) (t : r ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = q^2+r ∧ Thin G ∧ ∀ x, q ≤ G.degree x := by
  obtain ⟨K,I,J,e,c⟩ := binary_field i u
  obtain ⟨A,a,_,b⟩ := exists_subsuperset_card_eq
    (show ({0}:Finset K) ⊆ univ from subset_univ _)
    (show #({0}:Finset K) ≤ r by simpa using s)
    (show r ≤ #(univ:Finset K) by simpa [e] using t)
  refine ⟨↥(everything A),inferInstance,Plane.restrict (everything A),inferInstance,?_,
    Plane.thin_restrict _,fun x => e ▸ pole_degree c (a (mem_singleton_self _)) x⟩
  rw [Fintype.card_coe,everything,card_disjSum,b,card_univ,Fintype.card_prod,e,sq]

theorem top_band (i : k ≠ 0) (u : q = 2^k) (a : q^2 < n+q) (b : n ≤ q^2) :
    ramsey n = n+q+1 := by
  apply le_antisymm (Plane.at_most q (binary_power i u).two_le b)
  obtain ⟨V,I,G,J,e,g,f⟩ := pole_order (r := n+q-q^2) i u (by omega) (by omega)
  exact ramsey_lower (e.trans (by omega)) g f

theorem top_degree (i : k ≠ 0) (u : q = 2^k) (s : 1 ≤ r) (t : r ≤ q) :
    force4 (q^2+r) = q+1 := by
  have c := (binary_power i u).two_le
  apply le_antisymm
  · apply force4_upper
    intro G h f
    let x : Fin (q^2+r) := ⟨0,by omega⟩
    have w : G.degree x * q ≤ #(reach G x) := by
      rw [h.sum_paths,← card_neighborFinset_eq_degree G x,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun y _ => by have := f y; omega
    have e := partition G x
    rw [Fintype.card_fin] at e
    nlinarith [Nat.mul_le_mul_right q (f x),Nat.zero_le ((gap G).degree x)]
  obtain ⟨V,I,G,J,e,g,f⟩ := pole_order i u s t
  exact force4_lower e (by omega) g f
#print axioms pole_order
#print axioms top_band
#print axioms top_degree
end Bounds552.Rows
