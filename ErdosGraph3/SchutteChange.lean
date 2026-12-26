import ErdosGraph3.SchuttePath

/-!
# Changing the order of sampling in a predecessor chain

A comparison designates one round. After fixing its chosen predecessor q,
one may bias each earlier sample using q. The subsequent samples can then
be drawn before the designated sample. In particular the last bias can
depend on the entire later history. The cost is a single factor |V|,
independent of the number of earlier rounds that were biased.
-/

noncomputable section
namespace Bounds902.Sample
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} {n : ℕ}

structure Comparison (V : Type*) where
  delay : ℕ
  before : ℕ → V → Option (V → Rate)
  after : List (Finset V) → V → Rate

def tilt (n : ℕ) (R : Finset V) (o : Option (V → Rate)) (U : Finset V) : ℝ :=
  match o with
  | none => 1
  | some w => ratio n R R w U

omit [Fintype V] in
theorem tilt_nonneg (n : ℕ) (R : Finset V) (o : Option (V → Rate)) (U : Finset V) :
    0 ≤ tilt n R o U := by
  cases o with
  | none => exact zero_le_one
  | some w => exact mul_nonneg (size_nonneg n R) (mass_pos R w U).le

omit [Fintype V] in
theorem tilt_fair {R : Finset V} (h : n ≤ R.card) (o : Option (V → Rate)) :
    avg n R (tilt n R o) ≤ 1 := by
  cases o with
  | none => exact (avg_const h 1).le
  | some w => exact fair h w

namespace Selector
variable (F : Selector G n)

theorem expect_zero (d : ℕ) (R : Finset V) :
    F.expect d R (fun _ => 0) = 0 := by
  induction d generalizing R with
  | zero => rfl
  | succ d ih => simp [expect,ih,avg]

/-- A weighted comparison with i rounds remaining before the reversal. -/
def placed (C : Comparison V) : ℕ → (V → ℝ) → Finset V → List (Finset V) → ℝ
  | _, _, _, [] => 0
  | 0, w, R, U::us =>
      w (F.pick U) * ratio n R (R \ F.next R U) (C.after us) U
  | i+1, w, R, U::us =>
      placed C i (fun x => w x * tilt n R (C.before i x) U) (F.next R U) us

theorem placed_nonneg (C : Comparison V) (i : ℕ) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (R : Finset V) (us : List (Finset V)) : 0 ≤ F.placed C i w R us := by
  induction i generalizing R w us with
  | zero =>
    cases us with
    | nil => exact le_refl _
    | cons U us =>
      exact mul_nonneg (hw _) (mul_nonneg (size_nonneg _ _) (mass_pos _ _ _).le)
  | succ i ih =>
    cases us with
    | nil => exact le_refl _
    | cons U us =>
      rw [placed]
      exact ih _ (fun x => mul_nonneg (hw x) (tilt_nonneg _ _ _ _)) _ _

private theorem fixed_label (C : Comparison V) {d : ℕ} {R : Finset V}
    (ready : Ready G n (d+1) R) (x : V) {b : ℝ} (hb : 0 ≤ b) :
    avg n R (fun U => if F.pick U = x then
      F.expect d (child G R x) (fun us =>
        b * ratio n R (R \ child G R x) (C.after us) U) else 0) ≤ b := by
  rw [Ready] at ready
  let Z := child G R x
  let g := fun U us => if F.pick U = x then b * ratio n R (R \ Z) (C.after us) U else 0
  have eq : ∀ U, (if F.pick U = x then F.expect d Z (fun us =>
      b * ratio n R (R \ Z) (C.after us) U) else 0) = F.expect d Z (g U) := by
    intro U
    by_cases h : F.pick U = x
    · simp [g,h]
    · simp [g,h,expect_zero]
  change avg n R (fun U => if F.pick U = x then F.expect d Z (fun us =>
      b * ratio n R (R \ Z) (C.after us) U) else 0) ≤ b
  simp_rw [eq]
  rw [swap]
  apply F.expect_le (ready.2 x)
  intro us
  have sub : ∀ U ∈ R.powersetCard n, F.pick U = x → U ⊆ R \ Z := by
    intro U hu he
    unfold Z
    rw [← he]
    exact F.remainder hu
  have bound := restricted ready.1 (C.after us) (fun U => F.pick U = x) sub
  have res := mul_le_mul_of_nonneg_left bound hb
  rw [mul_one,← avg_mul] at res
  simpa only [g,mul_ite,mul_zero] using res

theorem budget (C : Comparison V) {d i : ℕ} (lt : i < d)
    {R : Finset V} (ready : Ready G n d R)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    F.expect d R (F.placed C i w R) ≤ ∑ x, w x := by
  induction i generalizing d R w with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      let g := fun U (x : V) => if F.pick U = x then
        F.expect d (child G R x) (fun us =>
          w x * ratio n R (R \ child G R x) (C.after us) U) else 0
      calc
        _ = avg n R (fun U => ∑ x, g U x) := by simp [g,expect,placed,next]
        _ = ∑ x, avg n R (fun U => g U x) := avg_sum _ _ _ _
        _ ≤ _ := sum_le_sum fun x _ => F.fixed_label C ready x (hw x)
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Ready] at ready
      rw [expect]
      calc
        _ ≤ avg n R (fun U => ∑ x, w x * tilt n R (C.before i x) U) := by
          apply avg_mono
          intro U _
          simp only [placed]
          exact ih (by omega : i < d) (ready.2 (F.pick U)) _
            (fun x => mul_nonneg (hw x) (tilt_nonneg _ _ _ _))
        _ = ∑ x, avg n R (fun U => w x * tilt n R (C.before i x) U) := avg_sum _ _ _ _
        _ ≤ _ := by
          refine sum_le_sum fun x _ => ?_
          rw [avg_mul]
          exact (mul_le_mul_of_nonneg_left (tilt_fair ready.1 (C.before i x)) (hw x)).trans_eq
            (mul_one _)

def score (R : Finset V) (us : List (Finset V)) (C : Comparison V) : ℝ :=
  F.placed C C.delay (fun _ => 1) R us

theorem score_bound {d : ℕ} {R : Finset V} (ready : Ready G n d R)
    (C : Comparison V) (hc : C.delay < d) :
    F.expect d R (fun us => F.score R us C) ≤ (Fintype.card V : ℝ) := by
  simpa [score] using F.budget C hc ready (fun _ => 1) (fun _ => zero_le_one)

theorem score_nonneg (R : Finset V) (us : List (Finset V)) (C : Comparison V) :
    0 ≤ F.score R us C :=
  F.placed_nonneg C _ _ (fun _ => zero_le_one) R us

private theorem total_bound {d : ℕ} {R : Finset V} (ready : Ready G n d R)
    (cs : List (Comparison V)) (valid : ∀ C ∈ cs, C.delay < d) :
    F.expect d R (fun us => (cs.map (F.score R us)).sum) ≤
      (cs.length : ℝ) * (Fintype.card V : ℝ) := by
  induction cs with
  | nil => simp [expect_zero]
  | cons C cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ,add_mul,
      one_mul]
    rw [expect_add,add_comm (F.expect d R _)]
    exact add_le_add (ih fun c hc => valid c (List.mem_cons_of_mem _ hc))
      (F.score_bound ready C (valid C (List.mem_cons_self)))

private theorem single_le (R : Finset V) (us : List (Finset V))
    (cs : List (Comparison V)) :
    0 ≤ (cs.map (F.score R us)).sum ∧
    ∀ C ∈ cs, F.score R us C ≤ (cs.map (F.score R us)).sum := by
  induction cs with
  | nil => simp
  | cons C cs ih =>
    rw [List.map_cons, List.sum_cons]
    have hp := F.score_nonneg R us C
    refine ⟨add_nonneg hp ih.1, ?_⟩
    intro D hd
    rcases List.mem_cons.mp hd with eq | rest
    · subst D
      exact le_add_of_nonneg_right ih.1
    · exact (ih.2 D rest).trans (le_add_of_nonneg_left hp)

/-- One and the same path works for all the comparisons. -/
theorem simultaneous {d : ℕ} {R : Finset V} (ready : Ready G n d R)
    (cs : List (Comparison V)) (valid : ∀ C ∈ cs, C.delay < d) :
    ∃ us, F.Paths d R us ∧ ∀ C ∈ cs,
      F.score R us C ≤ (cs.length : ℝ) * (Fintype.card V : ℝ) := by
  obtain ⟨us, path, low⟩ := F.exists_path ready (F.total_bound ready cs valid)
  exact ⟨us, path, fun C hc => ((F.single_le R us cs).2 C hc).trans low⟩

#print axioms simultaneous
end Selector
end Bounds902.Sample
