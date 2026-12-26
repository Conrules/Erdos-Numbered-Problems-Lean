import ErdosGraph3.StarPairs
import ErdosGraph3.StarLocal

/-!
# Controlling a set of vertices with few internal neighbours

For a set of size s inducing maximum degree c, count the
neighbours in that set at the vertices outside it. Squaring
their sum is enough to obtain a quadratic restriction on s.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m r : ℕ} {S : Finset V} {c : ℝ}

theorem Near.sparse_card (h : Near G m r) (hc : c ≤ (m : ℝ)+1)
    (sub : ∀ x ∈ S, hit G S x ≤ c) :
    ((m : ℝ)+1-c)^2 * #S ≤ ((Fintype.card V : ℝ) - #S)*(#S+(m : ℝ)) := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
    positivity
  have pos : 0 < (#S : ℝ) := by exact_mod_cast card_pos.mpr ne
  have a := sum_le_sum sub
  rw [sum_const,nsmul_eq_mul] at a
  have e := sum_compl_add_sum S (hit G S)
  rw [h.hits] at e
  have l : ((m : ℝ)+1-c) * #S ≤ ∑ x ∈ Sᶜ, hit G S x := by linarith only [e,a]
  have upper : (∑ x ∈ Sᶜ, hit G S x ^ 2) ≤ (#S : ℝ)*((#S : ℝ)+m) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (h.hit_square S)
  have l0 := mul_nonneg (sub_nonneg.mpr hc) pos.le
  have z := (pow_le_pow_left₀ l0 l 2).trans (sq_sum_le_card_mul_sum_sq (s := Sᶜ) (f := hit G S))
  have u := z.trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))
  rw [Finset.card_compl,Nat.cast_sub S.card_le_univ] at u
  apply le_of_mul_le_mul_right _ pos
  linarith only [u]

theorem Near.lighter (h : Near G m r) (hr : r < m) (x : V) :
    ∃ y, G.Adj x y ∧ ¬ (gap G).Adj x y := by
  by_contra! no
  have e : G.neighborFinset x ⊆ (gap G).neighborFinset x := by
    intro y hy
    rw [mem_neighborFinset] at hy ⊢
    exact no y hy
  have p := card_le_card e
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,h.red,h.missing] at p
  omega

def heavy (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :=
  univ.filter fun x => c ≤ #(unpaired G x)

@[simp] theorem mem_heavy {s : ℕ} {x : V} :
    x ∈ heavy G s ↔ s ≤ #(unpaired G x) := by simp [heavy]

theorem Near.heavy_neighbors (h : Near G m r) {s : ℕ} (hs : r < 2*s) {x : V}
    (hx : x ∈ heavy G s) : hit G (heavy G s) x ≤ #(unpaired G x) := by
  rw [hit_card,Nat.cast_le]
  apply card_le_card
  intro y hy
  rw [mem_inter,mem_heavy,mem_neighborFinset] at hy
  rw [mem_heavy] at hx
  refine mem_unpaired.mpr ⟨hy.2,?_⟩
  by_contra z
  have t := h.local_bound hy.2 z
  omega

#print axioms Near.sparse_card
#print axioms Near.heavy_neighbors
end Bounds552
