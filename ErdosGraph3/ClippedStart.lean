import ErdosGraph3.ClippedState

/-!
# Initial tests and validity of later rows

Initialize every site at weight one. Thereafter positive entries in a row
are compatible with all required edges to the current partial copy.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D k M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

lemma Plan.start (H : SimpleGraph W) (b : Board G B n D k)
    (q : Margin n D k M a d t) (f : W → V) (sz : #R ≤ t) :
    Plan H G B n D k M a t ∅ R f (fun _ _ => 1) := by
  have contact_le : contact G B (fun _ => 1) (fun _ => 1) ≤ n*D := by
    rw [contact_eq]
    simp only [one_mul]
    simpa only [mul_one] using b.constant (c := (1:ℝ)) zero_le_one
  have edge : edgeTest G B n D k M a 0 0 (fun _ => 1) (fun _ => 1) ≤ 1 := by
    rw [edgeTest,test,Real.exp_le_one_iff]
    have c := sub_nonpos.mpr ((div_le_iff₀ b.dp).mpr contact_le)
    simpa only [zero_add,Nat.cast_zero,zero_mul,sub_zero] using
      mul_nonpos_of_nonneg_of_nonpos (div_pos q.ap b.np).le c
  have cr : creditTest B n D k M a 0 (fun _ => 1) = 1 := by
    simp [creditTest,test,mass,b.size]
  constructor
  · constructor <;> simp
  · exact fun _ _ _ _ => ⟨Or.inr le_rfl,q.cap.le⟩
  · simp
  calc
    _ ≤ ∑ _y ∈ R, ((1:ℝ)+t) := by
      apply sum_le_sum
      intro y _
      have e : ∀ v, deg H ∅ v = 0 := by simp [deg,near]
      simp only [rowBill,e,cr]
      apply add_le_add (le_refl _)
      refine (sum_le_sum (fun _ _ => edge)).trans ?_
      simpa using (show (#R:ℝ) ≤ t by exact_mod_cast sz)
    _ = (#R:ℝ)*(1+t) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) (by positivity)

lemma Plan.still (s : Plan H G B n D k M a t T R f w)
    (hx : x ∉ T) (hy : y ∈ R) (h : Choice P G n D M (w x)) (z : V)
    {i : V} (hi : i ∈ B) (pos : 0 < nextRows P H G M w x z y i) :
    ∀ u ∈ insert x T, H.Adj u y → ¬ G.Adj (Function.update f x z u) i := by
  intro u hu e
  unfold nextRows at pos
  rcases mem_insert.mp hu with rfl | sy
  · rw [Function.update_self]
    intro r
    have a := lt_of_lt_of_le pos (show nextRows P H G M w u z y i ≤ P.row G (w y) z i by
      rw [nextRows,if_pos e]; exact min_le_right ..)
    simp [Law.row,r] at a
  rw [Function.update_of_ne (show u ≠ x from fun e => hx (e ▸ sy))]
  apply s.valid y hy i hi _ u sy e
  split at pos
  · have a := lt_of_lt_of_le pos (min_le_right ..)
    unfold Law.row at a
    split at a
    · exact (lt_irrefl _ a).elim
    · simpa using (lt_div_iff₀ (h.safe.pos hi)).mp a
  exact pos

#print axioms Plan.start
#print axioms Plan.still
end Bounds567.Packing.Clipped
