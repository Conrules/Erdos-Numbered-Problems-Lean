import ErdosGraph3.LatinDensity
import ErdosGraph3.LatinSlack

/-!
# The margins for two independent partitions

In a completely balanced colouring on 8d+1 vertices, let each
family of eight pools have size d and be internally disjoint.
Each family omits one vertex. For each symbol the corresponding
line of eight cells has between d^2-d and d^2 occurrences.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical
variable {V : Type*} {U W : I → Finset V} {d : ℕ} {c : V → V → I}

structure Groups (W : I → Finset V) (d : ℕ) : Prop where
  size : ∀ j, #(W j) = d
  separate : ((univ : Finset I) : Set I).PairwiseDisjoint W

def mass (c : V → V → I) (U W : I → Finset V) : Counts :=
  fun i j a => ∑ x ∈ U i, ∑ z ∈ W j, if x ≠ z ∧ c x z = a then 1 else 0

theorem gap_eq (c : V → V → I) (L : I → I → I) (u : Groups U d)
    (w : Groups W d) (i j : I) :
    gap (d^2) (mass c U W) L i j = ∑ x ∈ U i, errors c L W i x j := by
  have eq : mass c U W i j (L i j) + (∑ x ∈ U i, errors c L W i x j) = d^2 := by
    unfold mass errors wrong
    rw [← sum_add_distrib]
    simp only [sum_boole,Nat.cast_id,card_filter_add_card_filter_not,w.size,sum_const,
      smul_eq_mul,u.size,sq]
  unfold gap
  omega

theorem price_eq (c : V → V → I) (L : I → I → I) (u : Groups U d)
    (w : Groups W d) : price (d^2) (mass c U W) L = cost c L U W := by
  refine sum_congr rfl fun i _ => ?_
  simp only [gap_eq c L u w,defects,rowCost]
  rw [sum_comm]

variable [Fintype V]

theorem mass_swap (h : Balanced c d) (U W : I → Finset V) (i j a : I) :
    mass c U W i j a = mass c W U j i a := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by
    simp only [ne_comm (a := x) (b := z),h.symm x z]

private theorem point (h : Balanced c d) (w : Groups W d) (x : V) (a : I) :
    let m := ∑ j, ∑ z ∈ W j, if x ≠ z ∧ c x z = a then (1:ℕ) else 0
    m ≤ d ∧ d ≤ m + 1 := by
  let S := univ.biUnion W
  let f := fun z => if x ≠ z ∧ c x z = a then (1:ℕ) else 0
  have sz : #S = 8*d := by
    rw [show S = univ.biUnion W from rfl,card_biUnion w.separate]
    simp [w.size]
  have comp : #Sᶜ = 1 := by
    have total := h.order x
    rw [Fintype.card_fin] at total
    have both := card_add_card_compl S
    omega
  have low : (∑ z ∈ Sᶜ, f z) ≤ 1 := by
    unfold f
    rw [sum_boole,← comp]
    exact card_filter_le _ _
  have all : ∑ z, f z = d := by
    unfold f
    rw [sum_boole,Nat.cast_id]
    convert h.degree x a using 3
  rw [← sum_add_sum_compl S f] at all
  dsimp only
  have eq : (∑ j, ∑ z ∈ W j, if x ≠ z ∧ c x z = a then (1:ℕ) else 0) =
      ∑ z ∈ S, f z := (sum_biUnion w.separate).symm
  rw [eq]
  omega

private theorem line (h : Balanced c d) (u : Groups U d) (w : Groups W d) (i a : I) :
    (∑ j, mass c U W i j a) ≤ d^2 ∧ d^2 ≤ (∑ j, mass c U W i j a) + d := by
  have p := sum_le_sum (s := U i) fun x _ => (point h w x a).1
  have q := sum_le_sum (s := U i) fun x _ => (point h w x a).2
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,u.size] at p q
  unfold mass
  rw [sum_comm,sq]
  exact ⟨p,q⟩

theorem complete_margins (h : Balanced c d) (u : Groups U d) (w : Groups W d) :
    Margins (d^2) d (mass c U W) := by
  refine ⟨line h u w,fun j a => ?_⟩
  simp only [mass_swap h U W]
  exact line h w u j a

#print axioms complete_margins
end Bounds811.Latin
