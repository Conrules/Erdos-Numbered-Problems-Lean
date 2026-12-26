import ErdosGraph3.StarHubs

/-!
# The first two moments for defect three and even degree

The neighbourhood comparison costs at most six internal
neighbours for every dominating triple. A triple with no
dominating vertex has at most one edge.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x : V}

theorem Near.three_level (h : Near G m 3) (odd : Odd m) (x : V) :
    #(unpaired G x) = 0 ∨ #(unpaired G x) = 2 := by
  obtain ⟨j,hj⟩ := odd
  obtain ⟨k,hk⟩ := h.parity x
  have b := h.bound x
  omega

theorem Near.three_first (h : Near G m 3) (odd : Odd m) :
    first G = 2*(#(heavy G 2) : ℝ) := by
  rw [first_formula (h.three_level odd) (by decide)]
  push_cast
  ring

theorem Near.three_no_hub (h : Near G m 3) (nh : ¬ Hub G x) :
    inside G ((gap G).neighborFinset x) ≤ 2 := by
  let S := (gap G).neighborFinset x
  have c : #S = 3 := (card_neighborFinset_eq_degree ..).trans (h.missing x)
  have bound (a : V) (ha : a ∈ S) : hit G S a ≤ 1 := by
    rw [hit_card,Nat.cast_le_one]
    by_contra! big
    have su : S ∩ G.neighborFinset a ⊆ S.erase a := by
      intro u hu
      rw [mem_inter,G.mem_neighborFinset] at hu
      exact mem_erase.mpr ⟨hu.2.ne.symm,hu.1⟩
    have eq := Finset.eq_of_subset_of_card_le su (by rw [card_erase_of_mem ha,c]; omega)
    apply nh
    refine ⟨a,((gap G).mem_neighborFinset _ _).mp ha,?_⟩
    intro b xb ba
    have z : b ∈ S.erase a := mem_erase.mpr ⟨ba,((gap G).mem_neighborFinset _ _).mpr xb⟩
    rw [← eq] at z
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp z).2
  have v := sum_le_sum bound
  rw [sum_const,c,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at v
  obtain ⟨j,e⟩ := inside_even G S
  change inside G S ≤ 3 at v
  rw [e] at v
  have b : j < 2 := by
    exact_mod_cast (show (j : ℝ) < 2 by linarith only [v])
  change inside G S ≤ 2
  rw [e]
  have u : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ b
  linarith only [u]

theorem Near.three_second (h : Near G m 3) :
    second G ≤ 2*(Fintype.card V : ℝ) + 4* #(hubs G) := by
  rw [second_eq]
  have b (x : V) : inside G (rest G x) ≤ 2 + if Hub G x then 4 else 0 := by
    rw [← trim]
    split
    · have a := inside_easy G ((gap G).neighborFinset x)
      rw [card_neighborFinset_eq_degree,h.missing] at a
      norm_num at a ⊢
      exact a
    · simp only [add_zero]
      exact h.three_no_hub ‹_›
  have t := sum_le_sum (s := univ) (fun x _ => b x)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_univ] at t
  unfold hubs
  linarith only [t]

theorem Near.three_crowd (h : Near G m 3) (large : 5 ≤ m) (odd : Odd m) :
    ((m : ℝ)+1-2)^2 * #(heavy G 2) ≤
      ((Fintype.card V : ℝ) - #(heavy G 2))*(#(heavy G 2)+(m : ℝ)) := by
  have e : (5 : ℝ) ≤ m := by exact_mod_cast large
  apply h.sparse_card (by linarith)
  intro x hx
  have t := h.heavy_neighbors (by decide) hx
  have b := h.three_level odd x
  exact t.trans (by exact_mod_cast (show #(unpaired G x) ≤ 2 by omega))

theorem Near.three_hubs (h : Near G m 3) (large : 5 ≤ m) :
    ((m : ℝ)+1-6)^2 * #(hubs G) ≤
      ((Fintype.card V : ℝ) - #(hubs G))*(#(hubs G)+(m : ℝ)) := by
  have e : (5 : ℝ) ≤ m := by exact_mod_cast large
  apply h.sparse_card (by linarith)
  intro x hx
  exact (h.hubs_bound le_rfl hx).trans (by norm_num)

#print axioms Near.three_first
#print axioms Near.three_second
end Bounds552
