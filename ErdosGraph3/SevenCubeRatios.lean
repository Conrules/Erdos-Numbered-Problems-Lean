import ErdosGraph3.SevenCubeLinks
import Mathlib.Tactic.FieldSimp

/-!
# Adding the edge constraints without a maximum-degree loss

For a in N(x), write f(a) and r(a) for the degrees in F and R.
Sum f(b)/f(a) over b in F(a). Its value is at most d+1−r(a),
also for isolated vertices. Reversing every edge and applying
t+1/t ≥ 2 shows that the total is at least the sum of f.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

lemma am {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 2 ≤ p/q + q/p := by
  field_simp
  nlinarith [sq_nonneg (p-q)]

def ratio (G : SimpleGraph V) (x a b : V) : ℝ :=
  (#(high G x b):ℝ) / #(high G x a)

lemma ratio_row (no : ¬corner ⊑ G) (xa : a ∈ ns G x) :
    (∑ b ∈ high G x a, ratio G x a b) + #(seen G x a) ≤ (D G x:ℝ)+1 := by
  have t : #(seen G x a) ≤ D G x := card_filter_le _ _
  rcases (high G x a).eq_empty_or_nonempty with e|p
  · rw [e,sum_empty]
    have u : (#(seen G x a):ℝ) ≤ D G x := by exact_mod_cast t
    linarith
  have h : 0 < (#(high G x a):ℝ) := by exact_mod_cast card_pos.mpr p
  let c : ℝ := (D G x:ℝ)+1-#(seen G x a)
  have b : ∀ b ∈ high G x a, ratio G x a b ≤ c/#(high G x a) := by
    intro b hb
    apply div_le_div_of_nonneg_right _ h.le
    apply le_sub_iff_add_le.mpr
    exact_mod_cast edge_sum no (mem_filter.mp hb).1 (high_symm xa hb)
  rw [← le_sub_iff_add_le]
  exact (sum_le_sum b).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ h.ne'])

lemma reverse_ratio (G : SimpleGraph V) (x : V) :
    ∑ a ∈ ns G x, ∑ b ∈ high G x a, ratio G x a b =
      ∑ b ∈ ns G x, ∑ a ∈ high G x b, ratio G x a b := by
  apply sum_comm'
  intro a b
  exact ⟨fun t => ⟨high_symm t.1 t.2,(mem_filter.mp t.2).1⟩,
    fun t => ⟨(mem_filter.mp t.1).1,high_symm t.2 t.1⟩⟩

lemma ratio_total (G : SimpleGraph V) (x : V) :
    ∑ a ∈ ns G x, (#(high G x a):ℝ) ≤
      ∑ a ∈ ns G x, ∑ b ∈ high G x a, ratio G x a b := by
  have t : ∀ a ∈ ns G x, ∀ b ∈ high G x a,
      (2:ℝ) ≤ ratio G x a b + ratio G x b a := by
    intro a ha b hb
    exact am (by exact_mod_cast card_pos.mpr ⟨a,high_symm ha hb⟩)
      (by exact_mod_cast card_pos.mpr ⟨b,hb⟩)
  have e := sum_le_sum (fun a ha => sum_le_sum (t a ha))
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← Finset.sum_mul] at e
  have s := reverse_ratio G x
  linarith only [s,e]

theorem link_budget (no : ¬corner ⊑ G) (x : V) :
    (∑ a ∈ ns G x, #(high G x a)) + (∑ a ∈ ns G x, #(seen G x a)) ≤
      D G x * (D G x+1) := by
  have t := sum_le_sum (s := ns G x) (fun a ha => ratio_row no ha)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at t
  have r := (add_le_add_left (ratio_total G x) _).trans t
  unfold D at r ⊢
  exact_mod_cast r

#print axioms ratio_row
#print axioms ratio_total
#print axioms link_budget
end Bounds766.Seven
