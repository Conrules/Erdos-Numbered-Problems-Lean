import ErdosGraph3.TwelveInside

/-!
# Charging each incorrect edge according to its colour

For two different types, use weight five for the diagonal colour,
four for any other incorrect colour and zero for the prescribed
colour. Each unit pays for 24 ordered completions of the marked
entry. Both orientations of an edge are counted.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {d s e b k : ℕ}

variable {τ : V → I}

def weight (c : V → V → I) (τ : V → I) (x y : V) : ℕ :=
  if τ x = τ y then 0 else
    if c x y = 11 then 5 else if c x y = L (τ x) (τ y) then 0 else 4

def tally [Fintype V] (c : V → V → I) (τ : V → I) := ∑ x, ∑ y, weight c τ x y

theorem wrong_weight {x y : V} (hne : τ x ≠ τ y) (hc : c x y ≠ L (τ x) (τ y)) :
    4 ≤ weight c τ x y := by
  simp only [weight,if_neg hne,if_neg hc]
  split <;> decide

theorem five {x y : V} (hne : τ x ≠ τ y) (hc : c x y = 11) :
    weight c τ x y = 5 := by simp [weight,hne,hc]

variable [Fintype V]

theorem weight_symm (hc : Balanced c d) (τ : V → I) (x y : V) :
    weight c τ x y = weight c τ y x := by
  unfold weight
  simp only [hc.symm x y,symm (τ x) (τ y),eq_comm (a := τ x) (b := τ y)]

theorem weight_edge (hc : Balanced c d) (h : Core c U s e) (ht : Correct U τ)
    (close : ∀ x, Close c U x (τ x) s b) (hk : k+b+2*e ≤ s) (x y : V) :
    weight c τ x y * (24*k^5) ≤ #(anchored c univ τ (x,y)) := by
  by_cases hn : τ x = τ y
  · simp [weight,hn]
  have hxy : x ≠ y := fun e => hn (congrArg τ e)
  by_cases ha : c x y = L (τ x) (τ y)
  · have hne : c x y ≠ 11 := by rw [ha]; exact (diag_iff _ _).not.mpr hn
    rw [weight,if_neg hn,if_neg hne,if_pos ha,zero_mul]
    exact Nat.zero_le _
  have aux := fun {l} => lift_many (l := l) hc h ht (subset_univ _) (mem_univ _)
    (mem_univ _) hxy ha hk (close x) (close y)
  by_cases hw : c x y = 11
  · have he : Many (τ x) (τ y) (c x y) 120 := by rw [hw]; exact extra_count hn
    rw [five hn hw,← mul_assoc]
    exact aux he
  rw [weight,if_neg hn,if_neg hw,if_neg ha,← mul_assoc]
  exact aux (corner_count hn ha)

theorem weight_bound (hc : Balanced c d) (h : Core c U s e) (ht : Correct U τ)
    (close : ∀ x, Close c U x (τ x) s b) (hk : k+b+2*e ≤ s) :
    288*tally c τ*k^5 ≤ labelled c := by
  let A := marked c univ τ (0,0)
  have hs := sum_le_sum (s := univ ×ˢ (univ : Finset V)) (fun p _ =>
    weight_edge hc h ht close hk p.1 p.2)
  change (∑ p ∈ (univ : Finset V) ×ˢ univ, weight c τ p.1 p.2 * (24*k^5)) ≤
    ∑ p ∈ (univ : Finset V) ×ˢ univ, #(fibre A endpoints p) at hs
  unfold fibre at hs
  rw [← sum_mul,sum_product,sum_card_fiberwise_eq_card_filter A _ endpoints] at hs
  have hu := hs.trans (card_filter_le _ _)
  change tally c τ * (24*k^5) ≤ #A at hu
  have hv : 12*#A ≤ labelled c := all_marks c univ τ
  linarith only [hu,hv]

#print axioms weight_bound
end Bounds811.Twelve
