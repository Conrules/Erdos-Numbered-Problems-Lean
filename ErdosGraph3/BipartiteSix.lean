import ErdosGraph3.BipartiteFringe
import ErdosGraph3.BipartitePredecessor

/-!
# Extending the range of R_k(K(2,t+1)) ≤ t k² + k

With k ≥ 25 the bound holds for t = 4k−7, 4k−6 and,
when k is even, 4k−5. This leaves a square parameter
at 4k−8 between these values and the previous interval.
-/

namespace Bounds558
open Extremal

variable {m k t : ℕ}

theorem upper_strip_irr (hm : 24 ≤ m) (lo : 4*m ≤ t+3)
    (hi : t+1 ≤ 4*m) : ¬ IsSquare (t*m+1) := by
  rintro ⟨u,e⟩
  rcases le_or_gt (2*m) u with h|h
  · nlinarith [Nat.mul_le_mul_right m hi,Nat.pow_le_pow_left h 2]
  · nlinarith [Nat.mul_le_mul_right m lo,Nat.pow_le_pow_left (show u+1 ≤ 2*m by omega) 2]

open scoped Classical in
theorem Extremal.Frame.even_corner {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℕ} {H : Finset V} (w : Frame G m t b H)
    (ev : Even (m+1)) : b = 1 := by
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => w.deg_drop x
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,w.order,
    G.sum_degrees_eq_twice_card_edges] at a
  have f := w.sum_drop
  have p : Even (size m t * top m t) := (ev.mul_right _).mul_right _
  have q : Odd (top m t) := by
    rw [show top m t = t*(m+1)+1 by unfold top; ring]
    exact (ev.mul_left t).add_one
  obtain ⟨i,h⟩ := p
  obtain ⟨j,g⟩ := q
  have := w.extra
  omega

open scoped Classical in
theorem Extremal.Frame.fringe {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℕ} {H : Finset V} (w : Frame G m t b H)
    (hm : 24 ≤ m) (lo : 4*m ≤ t+3) (hi : t+1 ≤ 4*m)
    (last : t+1 = 4*m → Even (m+1)) : False := by
  obtain ⟨P,a⟩ := w.stage (upper_strip_irr hm lo hi)
  have out : ∀ i ∈ highs H, i ∉ lows H := by
    intro i hi
    obtain ⟨j,g,rfl⟩ := Finset.mem_image.mp hi
    simpa [lows] using g
  obtain ⟨n,f⟩ := a.test_rank (border_nn _ _ _ _) w.residue_sign
    (border_int _ _ _ _) out w.hit_border (Nat.cast_nonneg m) (by exact_mod_cast w.count_high)
  let j := 4*m-t
  have jt : t+j = 4*m := by unfold j; omega
  have e : (t:ℚ) = 4*m-j := by rw [eq_sub_iff_add_eq]; exact_mod_cast jt
  have hb := w.extra
  rw [Nat.cast_sub (by omega : b ≤ t)] at f
  push_cast at f
  rw [e] at f
  by_cases h : j = 2 ∧ b = 0
  · rw [h.1,h.2,Nat.cast_ofNat,Nat.cast_zero,sub_zero] at f
    exact Trace.fringe_tight hm f
  have h₁ : j = 1 → b = 1 := fun g => w.even_corner (last (by omega))
  exact Trace.fringe_other (m := m) (j := j) (b := b) hm (by omega) f

theorem upper_fringe (hk : 25 ≤ k) (lo : 4*k ≤ t+7) (hi : t+5 ≤ 4*k)
    (last : t+5 = 4*k → Even k) : Forces k 2 (t+1) (t*k^2+k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [show t*(m+1)^2+(m+1) = size m t by unfold size top; ring]
  apply uniform (by omega) (by omega)
  intro G _ d
  obtain ⟨H,b,w⟩ := d.frame
  exact w.fringe (by omega) (by omega) (by omega) (fun _ => last (by omega))

theorem upper_six (hk : 25 ≤ k) (ht : 1 ≤ t) (hi : t+6 ≤ 4*k)
    (irr : ¬ IsSquare (t*(k-1)+1)) : Forces k 2 (t+1) (t*k^2+k) := by
  by_cases lo : 4*k ≤ t+7
  · exact upper_fringe hk lo (by omega) (by omega)
  by_cases h : t+9 ≤ 4*k
  · exact upper_wide hk ht h irr
  exfalso
  apply irr
  refine ⟨2*k-3,?_⟩
  have a : t+8 = 4*k := by omega
  have b : 2*k-3+3 = 2*k := by omega
  have c : k-1+1 = k := by omega
  nlinarith [congrArg (fun x => x^2) b,congrArg (fun x => x*t) c,congrArg (fun x => x*k) a]

theorem upper_five_even (hk : 25 ≤ k) (ev : Even k) (ht : 1 ≤ t) (hi : t+5 ≤ 4*k)
    (irr : ¬ IsSquare (t*(k-1)+1)) : Forces k 2 (t+1) (t*k^2+k) := by
  by_cases h : t+6 ≤ 4*k
  · exact upper_six hk ht h irr
  exact upper_fringe hk (by omega) hi (fun _ => ev)

theorem twentyfive_ninetyfive : Forces 25 2 95 58775 :=
  upper_fringe (k := 25) (t := 94) (by decide) (by decide) (by decide) (by omega)

theorem twentysix_hundred : Forces 26 2 100 66950 :=
  upper_fringe (k := 26) (t := 99) (by decide) (by decide) (by decide)
    (fun _ => ⟨13,by decide⟩)

#print axioms upper_fringe
#print axioms upper_six
#print axioms upper_five_even
#print axioms twentyfive_ninetyfive
#print axioms twentysix_hundred
end Bounds558
