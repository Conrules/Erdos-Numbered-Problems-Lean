import ErdosGraph3.CubeRootLoss
import ErdosGraph3.CubeGuide
import Mathlib.Logic.Equiv.Fintype

/-!
# Loss for a single layer and a single set of witnesses

Each word contributes once as a potential lower endpoint, once as
an upper one. We assign the missing predecessor of the empty word
to layer zero. The payment for using a set of witnesses depends
only on its size, even after restricting to a given layer and to
words avoiding the direction under consideration.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

variable {V : Type*} [LinearOrder V] {B C : Finset V} {i j : V}

def tag (k : ℕ) (x : Finset V) := ind (x.card = k) + ind (x.card - 1 = k)

def loss (B x : Finset V) : ℝ :=
  if B.card = 0 then 1 else |totalSpin B x| / B.card

def cost (k : ℕ) (i : V) (B x : Finset V) : ℝ :=
  if i ∈ x then 0 else tag k x * loss B x

omit [LinearOrder V] in
theorem tag_nn (k : ℕ) (x : Finset V) : 0 ≤ tag k x :=
  add_nonneg (ind_nn _) (ind_nn _)

theorem loss_nn (B x : Finset V) : 0 ≤ loss B x := by
  unfold loss
  split <;> positivity

theorem loss_toggle (h : i ∉ B) (x : Finset V) : loss B (toggle i x) = loss B x := by
  have e : totalSpin B (toggle i x) = totalSpin B x :=
    sum_congr rfl fun _ ha => spin_other (ne_of_mem_of_not_mem ha h) x
  simp only [loss,e]

theorem loss_map (e : Equiv.Perm V) (B x : Finset V) :
    loss (e.finsetCongr B) (e.finsetCongr x) = loss B x := by
  simp only [loss,Equiv.finsetCongr_apply,card_map,totalSpin,sum_map]
  have a (j : V) : spin (e.toEmbedding j) (x.map e.toEmbedding) = spin j x := by
    simp only [spin,mem_map']
  simp only [a]

variable [Fintype V]

omit [LinearOrder V] in
theorem tag_sum (x : Finset V) :
    ∑ k ∈ range (Fintype.card V + 1), tag k x = 2 := by
  have h := card_le_univ x
  have a : x.card < Fintype.card V + 1 := by omega
  have b : x.card - 1 < Fintype.card V + 1 := by omega
  have e (m : ℕ) (hm : m < Fintype.card V + 1) :
      (∑ k ∈ range (Fintype.card V + 1), ind (m = k)) = 1 := by
    rw [sum_eq_single_of_mem m (mem_range.mpr hm)
      (fun k _ ne => show ind (m = k) = 0 from if_neg ne.symm)]
    exact if_pos rfl
  simp only [tag,sum_add_distrib,e _ a,e _ b]
  norm_num

theorem total_cost (h : i ∉ B) :
    (∑ k ∈ range (Fintype.card V + 1), (uniform V).E (cost k i B)) =
      (uniform V).E (loss B) := by
  let g (x : Finset V) := if i ∈ x then (0 : ℝ) else loss B x
  have t (x : Finset V) : g x + g (toggle i x) = loss B x := by
    simp only [g,loss_toggle h,mem_toggle_self]
    split_ifs <;> simp_all
  have a (x : Finset V) : (∑ k ∈ range (Fintype.card V + 1), cost k i B x) = g x + g x := by
    by_cases hx : i ∈ x
    · simp [g,cost,hx]
    · simp only [g,cost,if_neg hx,← sum_mul,tag_sum,two_mul]
  rw [← mean_sum _ (fun k => cost k i B)]
  have u := (uniform V).congr t
  rwa [(uniform V).add,mean_toggle,← (uniform V).add,← (uniform V).congr a] at u

omit [Fintype V] in
theorem permute (hi : i ∉ B) (hj : j ∉ C) (hc : B.card = C.card) :
    ∃ e : Equiv.Perm V, e i = j ∧ e.finsetCongr B = C := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq B C hc
  have ni : σ i ∉ C := by
    rw [← hσ]
    simpa using hi
  let τ := Equiv.swap (σ i) j
  refine ⟨σ.trans τ,by simp [τ],?_⟩
  rw [← Equiv.finsetCongr_trans,Equiv.trans_apply,Equiv.finsetCongr_apply,Equiv.finsetCongr_apply,hσ]
  refine eq_of_subset_of_card_le ?_ (by simp)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  simpa only [Equiv.coe_toEmbedding,τ,Equiv.swap_apply_of_ne_of_ne
    (ne_of_mem_of_not_mem hb ni) (ne_of_mem_of_not_mem hb hj)] using hb

theorem cost_eq (hi : i ∉ B) (hj : j ∉ C) (hc : B.card = C.card) (k : ℕ) :
    (uniform V).E (cost k i B) = (uniform V).E (cost k j C) := by
  obtain ⟨e,rfl,rfl⟩ := permute hi hj hc
  rw [← mean_equiv e.finsetCongr (cost k (e i) (e.finsetCongr B))]
  apply (uniform V).congr
  intro x
  have a : e i ∈ e.finsetCongr x ↔ i ∈ x := by simp [Equiv.finsetCongr_apply]
  have b : (e.finsetCongr x).card = x.card := card_map _
  simp only [cost,a,loss_map,tag,b]

end Layer

#print axioms Layer.total_cost
#print axioms Layer.cost_eq
end Bounds86
