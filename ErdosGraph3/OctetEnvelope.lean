import ErdosGraph3.OctetVariance

/-!
# An agreement cap with the monochromatic correction

For an ordered pair write L for agreement and M for the count
of monochromatic triangles. If L ≤ K and K ≥ 3, the inequality
5K L² + 12K M ≤ (5K² + 12(d-1)) L follows from M ≤ min(L,d-1).
Summing keeps the variance and triangle contributions together.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical
open Bounds811.Latin

variable {V : Type*} [Fintype V] {c : V → V → I} {x y : V} {d K : ℕ}

theorem triangle_le (c : V → V → I) (x y : V) : mono c x y ≤ agreement c x y := by
  apply card_le_card
  intro z hz
  obtain ⟨_,h,_⟩ := mem_filter.mp hz
  simp only [mem_filter,mem_univ,true_and]
  exact h

theorem triangle_lt (h : Balanced c d) (ne : x ≠ y) : mono c x y < d := by
  rw [← h.degree x (c x y)]
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨_,⟨xz,_,_⟩,he⟩ := mem_filter.mp hz
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨xz,he⟩
  intro hs
  have mem : y ∈ ({z | x ≠ z ∧ c x z = c x y} : Finset V) := by simp [ne]
  have hx := hs (by simpa only [mem_filter] using mem : y ∈ _)
  exact (show Latin.same c x y y from (mem_filter.mp hx).2.1).2.1 rfl

private theorem envelope {L M D k : ℝ} (hn : 0 ≤ L) (hu : L ≤ k) (hk : 3 ≤ k)
    (he : M ≤ L) (hm : M ≤ D) :
    k*(5*(L-D)^2 + 12*M) ≤ (5*k^2+12*D-10*k*D)*L + 5*k*D^2 := by
  have a := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he)
  have b := mul_le_mul_of_nonneg_left hm hn
  have e := mul_nonneg (show 0 ≤ 5*k-12 by linarith only [hk])
    (mul_nonneg (sub_nonneg.mpr hu) hn)
  linarith only [a,b,e]

theorem local_cap (hc : Balanced c d) (ne : x ≠ y) (hk : 3 ≤ K)
    (hu : agreement c x y ≤ K) :
    (K:ℝ)*(5*(T c x y-d)^2+12*mono c x y) ≤
      (5*(K:ℝ)^2 + 12*(d-1:ℝ) - 10*K*(d-1:ℝ))*(T c x y-1) +
        5*K*(d-1:ℝ)^2 := by
  have low : (mono c x y:ℝ) ≤ d-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast triangle_lt hc ne
  have := envelope (L := agreement c x y) (k := K) (by positivity)
    (by exact_mod_cast hu) (by exact_mod_cast hk) (by exact_mod_cast triangle_le c x y) low
  unfold T
  linarith only [this]

variable [Nonempty V]

theorem cap_sum (hc : Balanced c d) (hk : 3 ≤ K)
    (hu : ∀ x y, x ≠ y → agreement c x y ≤ K) :
    (K:ℝ)*(5*spread c d + 12*triangles c) ≤
      Fintype.card V * 8 * (d:ℝ) *
        ((5*(K:ℝ)^2 + 12*(d-1:ℝ))*(d-1:ℝ) - 5*K*(d-1:ℝ)^2) := by
  have bound := offsum_mono fun x y ne => local_cap hc ne hk (hu x y ne)
  rw [offsum_mul,offsum_add,offsum_mul,offsum_mul,offsum_add,offsum_mul,
    offsum_sub,hc.off_T,hc.off_const,hc.off_const,Fintype.card_fin] at bound
  unfold spread triangles
  push_cast at bound
  linarith only [bound]

def gap (d K : ℕ) : ℝ :=
  (K:ℝ)*(12*(d:ℝ)^2 - 40*d - 7) - 5*(K:ℝ)^2*(d-1:ℝ) - 12*(d-1:ℝ)^2

theorem cap_cost (hc : Balanced c d) (hk : 3 ≤ K)
    (hu : ∀ x y, x ≠ y → agreement c x y ≤ K) {B : V → V → Finset V}
    (no : ∀ x y, ¬ Avoiding c x y (B x y)) :
    (Fintype.card V:ℝ)*8*d*gap d K ≤
      16*K*d*offsum (fun x y => (#(B x y):ℝ)) := by
  have p := mul_le_mul_of_nonneg_left (moment_cost hc B no) (Nat.cast_nonneg (α := ℝ) K)
  unfold gap
  linarith only [p,cap_sum hc hk hu]

#print axioms triangle_lt
#print axioms cap_sum
#print axioms cap_cost
end Bounds811.Octet
