import ErdosGraph3.Q3Paths

/-!
# A lower bound for the number of three-edge paths

Discard edges incident to vertices of degree below one quarter of the
average on their own side. If the averages are at least eight, at least
half the edges remain and each supplies many paths as its middle edge.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

variable {V : Type*} {A B : Finset V} {E F : V → V → Prop} {p q : V × V}

lemma light_sum (A : Finset V) (f : V → ℕ) (e : ℕ) :
    4 * ∑ x ∈ A.filter (fun x => 4 * #A * f x < e), f x ≤ e := by
  let L := A.filter (fun x => 4 * #A * f x < e)
  rcases A.eq_empty_or_nonempty with ha | ha
  · simp [ha]
  apply le_of_mul_le_mul_left _ (card_pos.mpr ha)
  calc
    _ = ∑ x ∈ L, 4 * #A * f x := by rw [← Finset.mul_sum]; unfold L; ring
    _ ≤ ∑ _x ∈ L, e := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ = #L * e := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

lemma heavy_edges (E : V → V → Prop) (A B : Finset V) :
    ∃ S ⊆ grid E A B, #(grid E A B) ≤ 2 * #S ∧ ∀ p ∈ S,
      #(grid E A B) ≤ 4 * #A * #(row E B p.1) ∧
      #(grid E A B) ≤ 4 * #B * #(col E A p.2) := by
  let e := #(grid E A B)
  let L := A.filter (fun x => 4 * #A * #(row E B x) < e)
  let R := B.filter (fun y => 4 * #B * #(col E A y) < e)
  let T := grid E L B ∪ grid E A R
  let S := grid E A B \ T
  have l : 4 * #(grid E L B) ≤ e := by
    rw [grid_rows]
    exact light_sum A (fun x => #(row E B x)) e
  have r : 4 * #(grid E A R) ≤ e := by
    rw [grid_cols]
    exact light_sum B (fun y => #(col E A y)) e
  have t : 2 * #T ≤ e := by
    have a := card_union_le (grid E L B) (grid E A R)
    unfold T
    omega
  refine ⟨S,sdiff_subset,?_,?_⟩
  · have s : #(grid E A B) ≤ #S + #T := by
      exact (card_le_card (show grid E A B ⊆ S ∪ T from
        fun p hp => mem_union.mpr (or_iff_not_imp_right.mpr fun x =>
          mem_sdiff.mpr ⟨hp,x⟩))).trans (card_union_le _ _)
    change e ≤ 2 * #S
    omega
  · intro p hp
    obtain ⟨g,notin⟩ := mem_sdiff.mp hp
    obtain ⟨a,b,c⟩ := mem_grid.mp g
    constructor
    · exact le_of_not_gt fun x => notin (mem_union.mpr (.inl
        (mem_grid.mpr ⟨mem_filter.mpr ⟨a,x⟩,b,c⟩)))
    · exact le_of_not_gt fun x => notin (mem_union.mpr (.inr
        (mem_grid.mpr ⟨a,mem_filter.mpr ⟨b,x⟩,c⟩)))

lemma excess {a e k : ℕ} (avg : 8*a ≤ e) (heavy : e ≤ 4*a*k) :
    e ≤ 8*a*(k-1) := by
  cases k with
  | zero => simp_all
  | succ k =>
    rw [Nat.succ_sub_one]
    linarith

theorem path_lower (a : 8 * #A ≤ #(grid E A B)) (b : 8 * #B ≤ #(grid E A B)) :
    #(grid E A B)^3 ≤ 128 * #A * #B * paths E A B := by
  obtain ⟨S,sub,sz,h⟩ := heavy_edges E A B
  let e := #(grid E A B)
  have cap (p : V × V) (hp : p ∈ S) : e^2 ≤ 64 * #A * #B * weight E A B p := by
    have u := Nat.mul_le_mul (excess a (h p hp).1) (excess b (h p hp).2)
    rw [weight]
    unfold e
    linarith only [u]
  calc
    _ = e*e^2 := by unfold e; ring
    _ ≤ 2 * #S * e^2 := Nat.mul_le_mul_right _ sz
    _ = 2 * ∑ _p ∈ S, e^2 := by simp [mul_assoc]
    _ ≤ 2 * ∑ p ∈ S, 64 * #A * #B * weight E A B p :=
      Nat.mul_le_mul_left _ (sum_le_sum cap)
    _ ≤ 2 * ∑ p ∈ grid E A B, 64 * #A * #B * weight E A B p :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
    _ = _ := by rw [← Finset.mul_sum,path_sum]; ring

#print axioms heavy_edges
#print axioms path_lower
end Bounds567.Cube
