import ErdosGraph3.TwelvePivots
import ErdosGraph3.TwelveDeficit

/-!
# Assigning types away from the abundant vertices

The Hall permutation is a row of the square unless the vertex
is abundant. In the former case, on every other group the same
row has to account for at least half the group: any large wrong
cell there could replace a single entry and yield a full board.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d q : ℕ}


omit [Fintype V] in
theorem half_group (h : 2*shortage U d ≤ d) (i : I) : d ≤ 2*#(U i) := by
  have h₁ : d-#(U i) ≤ shortage U d :=
    single_le_sum (f := fun j => d-#(U j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

def Follows (c : V → V → I) (U : I → Finset V) (x : V) (a : I) (q : ℕ) :=
  Tracks (profile c U x) a q ∧
  ∀ j, a ≠ j → #(U j) ≤ 2*profile c U x j (L a j)

omit [Fintype V] in
theorem tracks_off {X : Mass} {a : I} (h : Tracks X a q) (hn : ¬ Abundant X q)
    {j b : I} (hj : a ≠ j) (hb : b ≠ L a j) : X j b < q := by
  by_contra! large
  obtain ⟨S,hS,hf⟩ := corner_count hj hb
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #S by omega)
  refine hn ⟨first a b w,w.1,join j w.2,hf w hw,?_⟩
  intro z
  induction z using Fin.cases with
  | zero => exact large
  | succ i => simpa only [first,join_succ] using h (w.2 i)

theorem follow_row (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (ht : 2*shortage U d ≤ d)
    (hq : 2*(12+48*(q-1)) < d) (x : V) (hn : ¬ Abundant (profile c U x) q) :
    ∃ a, Follows c U x a q := by
  obtain ⟨π,hπ,hp⟩ := heavy_profile (q := q) hc hu x (by omega)
  have no : ¬ Found π := by
    rintro ⟨u,v,hf⟩
    exact hn ⟨π ∘ v,u,v,hf,fun j => hp _⟩
  obtain ⟨a,rfl⟩ := compatible hπ no
  refine ⟨a,hp,fun j hj => ?_⟩
  have hl := omit_small (profile c U x j) {L a j} (q := q-1) (by
    intro b hb
    have := tracks_off (a := a) hp hn hj (show b ≠ L a j by simpa using hb)
    omega)
  rw [sum_singleton] at hl
  have := profile_row c U x j
  have := half_group ht j
  omega

theorem follow_assignment (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (ht : 2*shortage U d ≤ d)
    (hq : 2*(12+48*(q-1)) < d) :
    ∃ τ : V → I, ∀ x ∈ (pivots c U q)ᶜ, Follows c U x (τ x) q := by
  have point (x : V) : ∃ a, x ∈ (pivots c U q)ᶜ → Follows c U x a q := by
    by_cases hx : Abundant (profile c U x) q
    · exact ⟨0,fun h => (mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,hx⟩)).elim⟩
    obtain ⟨a,ha⟩ := follow_row hc hu ht hq x hx
    exact ⟨a,fun _ => ha⟩
  choose τ hτ using point
  exact ⟨τ,hτ⟩

theorem group_cap (hc : Balanced c d) (ht : 2*shortage U d ≤ d) (hd : 0 < d)
    {B : Finset V} {τ : V → I} (hf : ∀ x ∈ Bᶜ, Follows c U x (τ x) q) (i : I) :
    #(group τ i) ≤ 2*d+#B := by
  let A := group τ i \ B
  obtain ⟨j,hj⟩ : ∃ j : I, i ≠ j := by
    by_cases he : i = 0
    · exact ⟨1,by rw [he]; decide⟩
    exact ⟨0,he⟩
  have each (x : V) (hx : x ∈ A) :
      #(U j) ≤ 2*#{y ∈ U j | edge c (L i j) x y} := by
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    have he := in_group_iff.mp hx
    have hh := (hf x (mem_compl.mpr hb)).2 j (he.symm ▸ hj)
    rw [he] at hh
    refine hh.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,he⟩
  have hs := sum_le_sum each
  rw [sum_const,smul_eq_mul,← mul_sum,← count_arcs] at hs
  have sub : arcs A (U j) (edge c (L i j)) ⊆ arcs univ (U j) (edge c (L i j)) :=
    filter_subset_filter _ (product_subset_product (subset_univ _) Subset.rfl)
  have hu := card_le_card sub
  rw [edge_last hc] at hu
  have hp : 0 < #(U j) := by have := half_group ht j; omega
  have ha : #A ≤ 2*d := Nat.le_of_mul_le_mul_right (by linarith only [hs,hu]) hp
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ha _)

#print axioms follow_assignment
#print axioms group_cap
end Bounds811.Twelve
