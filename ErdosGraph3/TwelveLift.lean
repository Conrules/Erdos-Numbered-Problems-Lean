import ErdosGraph3.TwelveFill

/-!
# Counting all lifts of a marked edge

The two endpoints may be outside the core. All five free
vertices lie in the core. At each position at most one
constraint is imposed by an endpoint, costing b choices,
and at most two more come from other free vertices.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d s e b k l : ℕ}

variable {A : Finset V} {τ : V → I} {x y : V}

theorem lift_one (hc : Balanced c d) (h : Core c U s e) (ht : Correct U τ)
    (ha : union U ⊆ A) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (hw : c x y ≠ L (τ x) (τ y)) (hk : k+b+2*e ≤ s)
    (cx : Close c U x (τ x) s b) (cy : Close c U y (τ y) s b)
    {t : Tail I} (ft : Fits (τ x) (τ y) (c x y) t) :
    k^5 ≤ #(fibre (anchored c A τ (x,y)) (names τ) t) := by
  let Y := fillCols c U x (τ x) t
  have hY (j : Fin 2) : k ≤ #(Y j) := by
    have hv : s ≤ #(Y j) + b := cx (t.2 j)
    omega
  rw [show 5 = 2+3 by rfl,pow_add]
  refine (Nat.mul_le_mul_right _ (product_bound _ hY)).trans (by_fibres _ _ freeCols ?_)
  intro z hz
  have hz' := in_product.mp hz
  have hz₀ : Close c U (join y z 0) (join (τ y) t.2 0) s b := cy
  have hyj (j : Fin 2) : Close c U (join y z j.succ) (join (τ y) t.2 j.succ) s e := by
    rw [join_succ,join_succ]
    exact h.near _ _ (mem_filter.mp (hz' j)).1
  have hl : k^3 ≤ #(product (fillRows c U y (τ y) t z)) :=
    row_choices h hz₀ (hyj 0) (hyj 1) t.1 hk
  refine hl.trans (by_injection _ _ (make x (join y z)) (make_inj _ _) ?_)
  intro r hr
  exact fill_copy hc ht ha hx hy ne hw ft hz' (in_product.mp hr)

theorem lift_many (hc : Balanced c d) (h : Core c U s e) (ht : Correct U τ)
    (ha : union U ⊆ A) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (hw : c x y ≠ L (τ x) (τ y)) (hk : k+b+2*e ≤ s)
    (cx : Close c U x (τ x) s b) (cy : Close c U y (τ y) s b)
    (many : Many (τ x) (τ y) (c x y) l) :
    l*k^5 ≤ #(anchored c A τ (x,y)) := by
  obtain ⟨S,hl,hs⟩ := many
  refine (Nat.mul_le_mul_right _ hl).trans (by_fibres _ _ (names τ) ?_)
  exact fun t ht' => lift_one hc h ht ha hx hy ne hw hk cx cy (hs t ht')

theorem lift_edges (hc : Balanced c d) (h : Core c U s e) (ht : Correct U τ)
    (ha : union U ⊆ A) (hk : k+b+2*e ≤ s)
    (close : ∀ x ∈ A, Close c U x (τ x) s b)
    (E : Finset (V × V))
    (good : ∀ x y, (x,y) ∈ E → x ∈ A ∧ y ∈ A ∧ x ≠ y ∧
      c x y ≠ L (τ x) (τ y) ∧ Many (τ x) (τ y) (c x y) l) :
    12*(#E*(l*k^5)) ≤ #(copies c A) := by
  refine le_trans (Nat.mul_le_mul_left _ (by_fibres E _ endpoints ?_)) (all_marks c A τ)
  rintro ⟨x,y⟩ he
  obtain ⟨hx,hy,ne,hw,m⟩ := good x y he
  exact lift_many hc h ht ha hx hy ne hw hk (close _ hx) (close _ hy) m

#print axioms lift_edges
end Bounds811.Twelve
