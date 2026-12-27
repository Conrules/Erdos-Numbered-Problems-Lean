import ErdosGraph3.TwelveSpread
import ErdosGraph3.TwelveFill

/-!
# Filling the last two columns of a prescribed pattern

The first row vertex and first column vertex are fixed. A choice of
one more column reduces the required number of candidates per row
from t + m*r to r. We count labelled completions with the fixed
pair in the first positions, so overlapping candidate lists are safe.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d m t r q k : ℕ}


def stage (m t r : ℕ) := t+m*r

structure Steps (m t q k : ℕ) : Prop where
  pos : 0 < t
  pay : t ≤ m*k
  wide : k+3*t ≤ q
  two : stage m t (stage m t k) ≤ q

theorem Steps.more (h : Steps m t q k) {r : ℕ} (hr : t ≤ m*r) :
    t ≤ m*stage m t r := by
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_right (h.pos.trans_le h.pay)
  exact le_trans (by unfold stage; omega : t ≤ 1*stage m t r) (Nat.mul_le_mul_right _ hm)

def startRows (c : V → V → I) (U : I → Finset V) (u : J → I) (j : I) (y : V) :=
  fun i => pool c U y (u i) (L j (u i))

omit [Fintype V] in
theorem three_rows {u v : J → I} {y : J → V} {r : J → V}
    (hr : r ∈ product (keepRows c u
      (keepRows c u (startRows c U u (v 0) (y 0)) (v 1) (y 1)) (v 2) (y 2))) :
    ∀ i, r i ∈ common c U y v (u i) := by
  intro i
  obtain ⟨ha,h₂⟩ := mem_filter.mp (in_product.mp hr i)
  obtain ⟨hb,h₁⟩ := mem_filter.mp ha
  obtain ⟨hu,h₀⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hu,fun j => ?_⟩
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

theorem Spread.two_cols (h : Spread c U m t) (hc : Balanced c d)
    (hs : Steps m t q k) {u v g : J → I} (hf : Full g u v)
    {x y : V} (hy : edge c (g 0) x y)
    (hx : ∀ j : J, j ≠ 0 → q ≤ profile c U x (v j) (g j))
    (hw : ∀ i, stage m t (stage m t k) ≤ #(startRows c U u (v 0) y i)) :
    k^5 ≤ #(fibre (copies c univ) endpoints (x,y)) := by
  let W := startRows c U u (v 0) y
  let X (j : J) := pool c U x (v j) (g j)
  have hw' (i) : W i ⊆ U (u i) := filter_subset _ _
  have sub (j) : X j ⊆ U (v j) := filter_subset _ _
  have h₁ := h.choose hs.pos (hs.more hs.pay) (sub 1) hw' hw
    (hs.wide.trans (hx 1 (by decide)))
  rw [show 5 = 4+1 by rfl,pow_succ']
  refine (Nat.mul_le_mul_right _ h₁).trans (by_fibres _ _ (fun z => z.2 1) ?_)
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  let W' := keepRows c u W (v 1) a
  have hw'' (i) : W' i ⊆ U (u i) := (filter_subset _ _).trans (hw' i)
  have h₂ := h.choose hs.pos hs.pay (sub 2) hw'' ha'
    (hs.wide.trans (hx 2 (by decide)))
  rw [pow_succ']
  refine (Nat.mul_le_mul_right _ h₂).trans (by_fibres _ _ (fun z => z.2 2) ?_)
  intro b hb
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  let Y : J → V := ![y,a,b]
  have ht (j : J) : x ≠ Y j ∧ c x (Y j) = g j := by
    fin_cases j
    · exact hy
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
  have hw₃ := product_bound _ hb'
  refine hw₃.trans (by_injection _ _ (make x Y) (make_inj _ _) ?_)
  intro r hr
  have hR := realize hc hf ht (three_rows (u := u) (v := v) (y := Y) (U := U) hr)
  refine in_fibre.mpr ⟨in_fibre.mpr ⟨in_fibre.mpr ⟨?_,rfl⟩,rfl⟩,rfl⟩
  exact in_copies.mpr ⟨hR,fun _ => mem_univ _,fun _ => mem_univ _⟩

#print axioms three_rows
#print axioms Spread.two_cols
end Bounds811.Twelve
