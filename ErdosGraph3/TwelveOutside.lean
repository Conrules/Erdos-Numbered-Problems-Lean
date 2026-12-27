import ErdosGraph3.TwelveCopies
import Mathlib.Algebra.BigOperators.Fin

/-!
# Additional copies passing through one vertex outside the core

A rich extra row permits at least q³ choices of the three columns. In each remaining row at least s−3e
vertices work. If the special vertex lies outside the core,
these copies will be separate even after removing labels.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d s e b q k : ℕ}

def special (c : V → V → I) (U : I → Finset V) (x : V) (u v : J → I) :=
  {z ∈ copies c univ | z.1 0 = x ∧ (∀ i : J, z.1 i.succ ∈ U (u i)) ∧
    ∀ j, z.2 j ∈ U (v j)}

omit [Fintype V] in
theorem row_choices (h : Core c U s e) {v : J → I} {y : J → V}
    (h₀ : Close c U (y 0) (v 0) s b)
    (h₁ : Close c U (y 1) (v 1) s e) (h₂ : Close c U (y 2) (v 2) s e)
    (u : J → I) (hk : k+b+2*e ≤ s) :
    k^3 ≤ #(product (fun i => common c U y v (u i))) := by
  apply product_bound
  intro i
  have := common_bound h h₀ h₁ h₂ (u i)
  omega

theorem Core.special_count (h : Core c U s e) (hc : Balanced c d)
    {x : V} (hr : Rich (profile c U x) q)
    (hk : k+3*e ≤ s) :
    ∃ u v, Function.Injective u ∧ Function.Injective v ∧ q^3*k^3 ≤ #(special c U x u v) := by
  obtain ⟨g,u,v,full,rich⟩ := hr
  refine ⟨u,v,full.rows,full.cols,?_⟩
  let Y := product (fun j => pool c U x (v j) (g j))
  have hy : q^3 ≤ #Y := by
    unfold Y product
    rw [Fintype.card_piFinset,Fin.prod_univ_three]
    exact rich
  refine (Nat.mul_le_mul_right _ hy).trans (by_fibres Y _ Prod.snd ?_)
  intro y he
  have hm (j : J) := mem_filter.mp (in_product.mp he j)
  have hp (j : J) : Close c U (y j) (v j) s e := h.near _ _ (hm j).1
  have hw := row_choices h (hp 0) (hp 1) (hp 2) u (by omega : k+e+2*e ≤ s)
  refine hw.trans (by_injection _ _ (make x y) (make_inj x y) ?_)
  intro r ha
  have hR := realize hc full (fun j => (hm j).2) (in_product.mp ha)
  refine in_fibre.mpr ⟨mem_filter.mpr ⟨?_,rfl,?_,fun j => (hm j).1⟩,rfl⟩
  · exact in_copies.mpr ⟨hR,fun _ => mem_univ _,fun _ => mem_univ _⟩
  intro i
  change join x r i.succ ∈ _
  rw [join_succ]
  exact (mem_filter.mp (in_product.mp ha i)).1

#print axioms Core.special_count
end Bounds811.Twelve
