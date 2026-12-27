import ErdosGraph3.TwelveArc

/-!
# Selecting a column under density hypotheses

For every pair of groups, subsets of size at least t and disjoint
from each other see the prescribed colour at density at least 1/m.
Selecting one column vertex must leave enough candidates for each
of three rows. The argument works for equal group indices as well.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {m t r k : ℕ}


def Spread (c : V → V → I) (U : I → Finset V) (m t : ℕ) : Prop :=
  ∀ i j, ∀ X ⊆ U i, ∀ Y ⊆ U j, Disjoint X Y → t ≤ #X → t ≤ #Y →
    #X*#Y ≤ m*#(arcs X Y (edge c (L i j)))

def fewer (c : V → V → I) (a : I) (X W : Finset V) (r : ℕ) :=
  {x ∈ X | #{y ∈ W | edge c a x y} < r}

theorem Spread.few (h : Spread c U m t) (ht : 0 < t) (htr : t ≤ m*r)
    {i j : I} {X W : Finset V} (hx : X ⊆ U i) (hw : W ⊆ U j)
    (hr : t+m*r ≤ #W) :
    #(fewer c (L i j) X W r) < t := by
  by_contra! large
  obtain ⟨B,hb,hsize⟩ := exists_subset_card_eq large
  have hu : m*r ≤ #(W \ B) := by
    have := card_le_card_sdiff_add_card (s := W) (t := B)
    omega
  have hh := h i j B (hb.trans ((filter_subset _ _).trans hx)) (W \ B)
    (sdiff_subset.trans hw) disjoint_sdiff hsize.ge (htr.trans hu)
  have ne : B.Nonempty := card_pos.mp (by omega)
  have low (x : V) (hx' : x ∈ B) :
      #{y ∈ W \ B | edge c (L i j) x y} < r :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ sdiff_subset)) (mem_filter.mp (hb hx')).2
  have hl := sum_lt_sum_of_nonempty ne low
  rw [sum_const,smul_eq_mul,← count_arcs] at hl
  have hm : 0 < m := Nat.pos_of_mul_pos_right (ht.trans_le htr)
  have hh' := (Nat.mul_le_mul_left #B hu).trans hh
  rw [mul_left_comm] at hh'
  exact (Nat.mul_lt_mul_of_pos_left hl hm).not_ge hh'

def keepRows (c : V → V → I) (u : J → I) (W : J → Finset V) (j : I) (y : V) :=
  fun i => {z ∈ W i | edge c (L j (u i)) y z}

def choices (c : V → V → I) (u : J → I) (W : J → Finset V) (j : I)
    (X : Finset V) (r : ℕ) :=
  {y ∈ X | ∀ i, r ≤ #(keepRows c u W j y i)}

theorem Spread.choose (h : Spread c U m t) (ht : 0 < t) (htr : t ≤ m*r)
    {u : J → I} {j : I} {X : Finset V} {W : J → Finset V}
    (hx : X ⊆ U j) (hw : ∀ i, W i ⊆ U (u i))
    (hr : ∀ i, t+m*r ≤ #(W i)) (hk : k+3*t ≤ #X) :
    k ≤ #(choices c u W j X r) := by
  let B (i : J) := fewer c (L j (u i)) X (W i) r
  have hb : #(univ.biUnion B) ≤ 3*t := by
    have he := sum_le_sum (s := univ) fun i _ => (h.few ht htr hx (hw i) (hr i)).le
    change (∑ i, #(B i)) ≤ ∑ _i : J, t at he
    simpa using card_biUnion_le.trans he
  have hs : X \ univ.biUnion B ⊆ choices c u W j X r := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨hy,fun i => ?_⟩
    by_contra! bad
    exact hn (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hy,bad⟩⟩)
  have := card_le_card_sdiff_add_card (s := X) (t := univ.biUnion B)
  have := card_le_card hs
  omega

#print axioms Spread.few
#print axioms Spread.choose
end Bounds811.Twelve
