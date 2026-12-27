import ErdosGraph3.OctetSixth

/-!
# Many pairs resilient to a prescribed number of bans

A single colour suffices to hit every rainbow tuple at fixed
poles. For the colour of the edge between the poles this costs
at most 2(d-1) columns, rather than the order of the graph.
This gives a density bound for robust pairs of poles.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {x y : V} {d u : ℕ}

def arm (c : V → V → I) (x y : V) :=
  (univ.filter fun z => x ≠ z ∧ c x z = c x y).erase y

theorem arm_size (hc : Balanced c d) (ne : x ≠ y) :
    #(arm c x y) = d-1 := by
  have size : #{z | x ≠ z ∧ c x z = c x y} = d := by
    rw [← hc.degree x (c x y)]
    congr 1
    ext
    simp
  unfold arm
  rw [card_erase_of_mem (by simp [ne]),size]

theorem single_colour (hc : Balanced c d) (x y : V) :
    ¬Avoiding c x y (arm c x y ∪ arm c y x) := by
  rintro ⟨_,Z,_,hz,bij⟩
  obtain ⟨⟨⟨z,hz'⟩,b⟩,he⟩ := bij.2 (c x y)
  obtain ⟨a,l,n⟩ := hz z hz'
  apply n
  cases b
  · change c y z = c x y at he
    exact mem_union_right _ (mem_erase.mpr ⟨a.symm,
      mem_filter.mpr ⟨mem_univ _,l,he.trans (hc.symm x y)⟩⟩)
  change c x z = c x y at he
  exact mem_union_left _ (mem_erase.mpr ⟨l.symm,mem_filter.mpr ⟨mem_univ _,a,he⟩⟩)

theorem small_ban (hc : Balanced c d) (u : ℕ) (x y : V) :
    ∃ B : Finset V, ¬Avoiding c x y B ∧
      #B ≤ u + if (x,y) ∈ strongPairs c u then 2*(d-1)-u else 0 := by
  by_cases strong : StrongPair c u x y
  · have ne := (strong ∅ (by simp)).1
    refine ⟨_,single_colour hc x y,?_⟩
    rw [if_pos (mem_strong.mpr strong)]
    have t := card_union_le (arm c x y) (arm c y x)
    rw [arm_size hc ne,arm_size hc ne.symm] at t
    omega
  have out := mt mem_strong.mp (show ¬ StrongPair c u (x,y).1 (x,y).2 from strong)
  unfold StrongPair at strong
  push Not at strong
  obtain ⟨B,lo,no⟩ := strong
  exact ⟨B,no,by rw [if_neg out]; omega⟩

variable [Nonempty V]

theorem robust_count (hc : Balanced c d) (hd : 18 ≤ d)
    (hu : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) (u : ℕ) :
    Fintype.card V*8*d*(d-18) <
      8*(Fintype.card V*8*d*u + #(strongPairs c u)*(2*(d-1)-u)) := by
  choose B no bd using small_ban hc u
  have low := below_mean hc (by omega) (by omega) hu no (by norm_num : (0:ℝ) < 8) (gap_two hd)
  rw [off_eq] at low
  have lower : Fintype.card V*8*d*(d-18) < 8*(∑ p ∈ off V, #(B p.1 p.2)) := by
    exact_mod_cast low
  apply lower.trans_le
  apply Nat.mul_le_mul_left
  have hi := sum_le_sum (s := off V) fun p _ => bd p.1 p.2
  rw [sum_add_distrib,sum_const,smul_eq_mul,off_card hc,← sum_filter,
    sum_const,smul_eq_mul] at hi
  exact hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (card_le_card (fun _ he => (mem_filter.mp he).2))) _)

theorem robust_pair (hc : Balanced c d) (hd : 8*u+18 ≤ d)
    (hu : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) :
    ∃ x y, StrongPair c u x y := by
  have b := robust_count hc (by omega) hu u
  have pos : 0 < #(strongPairs c u) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul,add_zero] at b
    have k := Nat.mul_le_mul_left (Fintype.card V*8*d) (show 8*u ≤ d-18 by omega)
    rw [mul_left_comm] at k
    exact b.not_ge k
  obtain ⟨⟨x,y⟩,hp⟩ := card_pos.mp pos
  exact ⟨x,y,mem_strong.mp hp⟩

theorem rainbow_eighteen (hc : Balanced c d) (hd : 18 ≤ d)
    (hu : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) : ∃ x y, RainbowAt c x y := by
  obtain ⟨x,y,hs⟩ := robust_pair (u := 0) hc hd hu
  obtain ⟨ne,Z,sz,h,bij⟩ := hs ∅ (by simp)
  exact ⟨x,y,ne,Z,sz,fun z hz => ⟨(h z hz).1,(h z hz).2.1⟩,bij⟩

#print axioms arm_size
#print axioms single_colour
#print axioms robust_count
#print axioms robust_pair
#print axioms rainbow_eighteen
end Bounds811.Octet
