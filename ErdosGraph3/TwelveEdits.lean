import ErdosGraph3.TwelveRatio

/-!
# A fixed global edit budget

Every edge between distinct vertices whose colour disagrees
with the given square is counted twice, once in each direction.
The global condition below allows d²/605000 undirected errors,
without constraints on where those errors occur.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d a : ℕ}


def edits (c : V → V → I) (U : I → Finset V) :=
  arcs univ univ fun x y =>
    x ≠ y ∧ ∃ i j, x ∈ U i ∧ y ∈ U j ∧ c x y ≠ L i j

theorem edit_pair (hc : Balanced c d) {i j : I} {X Y : Finset V}
    (hx : X ⊆ U i) (hy : Y ⊆ U j) (hd : Disjoint X Y) :
    2*(#X*#Y) ≤ 2*#(arcs X Y (edge c (L i j))) + #(edits c U) := by
  let e := edge c (L i j)
  let bad := fun x y => ¬ e x y
  let A := arcs X Y bad
  let B := arcs Y X (fun y x => bad x y)
  have ha : #A = #B := swap_arcs X Y bad
  have hg : #(arcs X Y e) + #A = #X*#Y := by
    rw [← card_product]
    have hb : A = {p ∈ X ×ˢ Y | ¬e p.1 p.2} := by
      ext z
      simp only [A,arcs,bad,mem_filter]
    rw [hb]
    exact card_filter_add_card_filter_not (s := X ×ˢ Y) (fun p => e p.1 p.2)
  have he : Disjoint A B := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h₁ h₂
    exact disjoint_left.mp hd (in_arcs.mp h₁).1 (in_arcs.mp h₂).1
  have sub : A ∪ B ⊆ edits c U := by
    rintro ⟨x,y⟩ h
    refine in_arcs.mpr ⟨mem_univ _,mem_univ _,?_⟩
    rcases mem_union.mp h with h|h
    · obtain ⟨h₁,h₂,hn⟩ := in_arcs.mp h
      have ne : x ≠ y := by rintro rfl; exact disjoint_left.mp hd h₁ h₂
      exact ⟨ne,i,j,hx h₁,hy h₂,fun eq => hn ⟨ne,eq⟩⟩
    obtain ⟨h₁,h₂,hn⟩ := in_arcs.mp h
    have ne : x ≠ y := by rintro rfl; exact disjoint_left.mp hd h₂ h₁
    refine ⟨ne,j,i,hy h₁,hx h₂,fun eq => hn ⟨ne.symm,?_⟩⟩
    rw [hc.symm y x,eq,symm]
  have hu := card_le_card sub
  rw [card_union_of_disjoint he] at hu
  change 2*(#X*#Y) ≤ 2*#(arcs X Y e) + #(edits c U)
  omega

theorem edits_spread (hc : Balanced c d) (he : 302500*#(edits c U) ≤ d^2) :
    Spread c U 2 (testSize 2 d) := by
  intro i j X hx Y hy hn hX hY
  have hs : d ≤ 550*testSize 2 d := by
    have h := (unit_bounds 2 d).1
    rw [show factor 2 = 1100 by decide] at h
    unfold testSize
    omega
  have hh := Nat.mul_le_mul (hs.trans (Nat.mul_le_mul_left _ hX))
    (hs.trans (Nat.mul_le_mul_left _ hY))
  have hl : #(edits c U) ≤ #X*#Y := by linarith only [he,hh]
  have h := edit_pair hc hx hy hn
  omega

theorem edits_lower [Nonempty V] (hc : Balanced c d)
    (hu : ((univ : Finset I) : Set I).PairwiseDisjoint U) (ht : 2*shortage U d ≤ d)
    (ha : 0 < a) (hd : densityThreshold 2 a ≤ d)
    (he : 302500*#(edits c U) ≤ d^2) :
    (110*42^3+1)*a*d^6 ≤ 42^3*(a*number c + d^6) :=
  density_lower hc hu ht (by decide) ha hd (edits_spread hc he)

#print axioms edit_pair
#print axioms edits_spread
#print axioms edits_lower
end Bounds811.Twelve
