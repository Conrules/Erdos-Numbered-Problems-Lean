import ErdosGraph3.BipartiteSaturation

/-!
# The two degree classes form an equitable partition

The low vertices all have degree d-1. Full-degree vertices
have t neighbours in the low class, whose induced graph is
(t-b)-regular. The residual shortfall is supported there.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

theorem mark_count (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (x : V) :
    hit G Hᶜ x = ∑ y ∈ G.neighborFinset x, if y ∈ H then 0 else 1 := by
  have u : (G.neighborFinset x).filter (fun y => y ∉ H) = G.neighborFinset x ∩ Hᶜ := by
    ext; simp
  rw [hit,← u,card_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases g : y ∈ H <;> simp [g]

theorem Frame.pre (h : Frame G m t b H) (hx : x ∈ H) :
    hit G Hᶜ x = t ∧ ∀ y ∈ G.neighborFinset x,
      (if y ∈ H then 0 else 1) = drop G m t y := by
  have a := h.high_row hx
  have l : loss G m t x = 0 := sum_eq_zero fun y _ => h.saturated hx y
  rw [l,zero_add] at a
  have e (y : V) (_ : y ∈ G.neighborFinset x) :
      (if y ∈ H then 0 else 1) ≤ drop G m t y := by
    split
    · exact Nat.zero_le _
    · rename_i j
      exact Nat.sub_pos_of_lt (h.low j)
  have p := sum_le_sum e
  rw [← mark_count,← a] at p
  have c := hit_compl G H x
  rw [h.high hx] at c
  have d : hit G Hᶜ x = t := by
    have := h.upper x
    unfold top at c
    omega
  refine ⟨d,(sum_eq_sum_iff_of_le e).mp ?_⟩
  rw [← mark_count,← a,d]

theorem Frame.drop_eq (h : Frame G m t b H) (x : V) :
    drop G m t x = if x ∈ H then 0 else 1 := by
  have p : 0 < #(G.neighborFinset x ∩ H) :=
    lt_of_lt_of_le (by have := h.spread; omega) (h.lower x)
  obtain ⟨i,hi⟩ := card_pos.mp p
  obtain ⟨a,c⟩ := mem_inter.mp hi
  exact ((h.pre c).2 x ((G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp a).symm)).symm

theorem Frame.low_degree (h : Frame G m t b H) (hx : x ∉ H) :
    G.degree x = t*m+t := by
  have a := h.deg_drop x
  rw [h.drop_eq,if_neg hx] at a
  exact Nat.add_right_cancel a

theorem Frame.low_hits (h : Frame G m t b H) (hx : x ∉ H) :
    hit G H x = t*m+b := by
  have a : ∑ i ∈ Hᶜ, hit G H i = ∑ _ ∈ Hᶜ, (t*m+b) := by
    rw [hit_swap]
    have e := sum_congr (s₁ := H) rfl fun i hi => (h.pre hi).1
    rw [e,sum_const,sum_const,smul_eq_mul,smul_eq_mul,h.card]
    have q := h.card_low
    have l := h.extra
    have f : b*b = b := by rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> decide
    have g := congrArg (fun w => w*(t*m+b)) q
    unfold width top at *
    linarith only [g,f]
  exact ((sum_eq_sum_iff_of_le (s := Hᶜ) (fun i _ => h.lower i)).mp
    a.symm x (mem_compl.mpr hx)).symm

theorem Frame.equitable (h : Frame G m t b H) (x : V) :
    hit G Hᶜ x + b * drop G m t x = t := by
  rw [h.drop_eq]
  by_cases u : x ∈ H
  · rw [if_pos u,mul_zero,add_zero,(h.pre u).1]
  have a := hit_compl G H x
  rw [h.low_degree u,h.low_hits u] at a
  rw [if_neg u,mul_one]
  omega

theorem Frame.sum_drop (h : Frame G m t b H) :
    (∑ x, drop G m t x) + b = top m t := by
  have e : univ.filter (fun i => i ∉ H) = Hᶜ := by ext; simp
  have a : (∑ x, drop G m t x) = #Hᶜ := by
    rw [← e,card_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [h.drop_eq]
    by_cases g : x ∈ H <;> simp [g]
  rw [a,h.card_low]

theorem Frame.sum_lack (h : Frame G m t b H) (x : V) :
    loss G m t x = drop G m t x * #Hᶜ := by
  have e := h.sum_row x
  have d : ∑ z ∈ G.neighborFinset x, drop G m t z = hit G Hᶜ x := by
    simp_rw [h.drop_eq,mark_count]
  rw [d] at e
  have r := congrArg (fun q => q * drop G m t x) h.card_low
  linarith only [e,r,h.equitable x]

#print axioms Frame.equitable
#print axioms Frame.sum_lack
end Bounds558.Extremal
