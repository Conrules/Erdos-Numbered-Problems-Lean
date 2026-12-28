import ErdosGraph3.PackRow

/-!
# Pointwise and aggregate changes in the weights

The survival correction increases weights slowly. For a downward jump,
retain the actual number of red neighbours in the monitored set.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a : ℝ} {d t : ℕ} {w : V → ℝ} {P : Law B} {U : Finset V}

lemma Law.hit_nonneg (P : Law B) (G : SimpleGraph V) (u : V) :
    0 ≤ P.hit G u := sum_nonneg fun z hz => P.nonneg z (near_subset hz)

lemma Law.Safe.gain (h : P.Safe G) {u : V} (hu : u ∈ B) (pos : 0 ≤ w u) :
    w u ≤ P.raised G w u ∧ P.raised G w u ≤ (1 + 2*P.hit G u) * w u := by
  have p := P.hit_nonneg G u
  unfold Law.raised
  rw [le_div_iff₀ (h.pos hu),div_le_iff₀ (h.pos hu)]
  constructor
  · nlinarith
  · have a : 1 ≤ (1 + 2*P.hit G u)*(1 - P.hit G u) := by nlinarith [h u hu]
    linarith only [mul_le_mul_of_nonneg_right a pos]

lemma Law.Safe.bounded (h : P.Safe G) (bw : Bounded B w M) :
    Bounded B (P.raised G w) (2*M) := by
  intro u hu
  obtain ⟨p,r⟩ := bw u hu
  obtain ⟨l,f⟩ := h.gain hu p
  exact ⟨p.trans l, f.trans (by nlinarith [h u hu])⟩

lemma Law.Light.gain (h : P.Light G n D M) (safe : P.Safe G)
    {u : V} (hu : u ∈ B) (pos : 0 ≤ w u) :
    P.raised G w u ≤ (1 + 8*D/n) * w u := by
  refine (safe.gain hu pos).2.trans (mul_le_mul_of_nonneg_right ?_ pos)
  linarith only [h.hit u hu, show 8*D/n = 2*(4*D/n) by ring]

lemma Law.Light.row_bound (h : P.Light G n D M) (safe : P.Safe G)
    {u : V} (hu : u ∈ B) (pos : 0 ≤ w u) (z : V) :
    0 ≤ P.row G w z u ∧ P.row G w z u ≤ exp (8*D/n) * w u := by
  unfold Law.row
  split
  · exact ⟨le_rfl,mul_nonneg (exp_pos _).le pos⟩
  exact ⟨pos.trans (safe.gain hu pos).1,(h.gain safe hu pos).trans
    (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (8*D/n)]) pos)⟩

lemma Law.Safe.loss_bound (h : P.Safe G) (bw : Bounded B w M) (sub : U ⊆ B) (z : V) :
    0 ≤ P.loss G w U z ∧ P.loss G w U z ≤ (deg G U z : ℝ) * (2*M) :=
  ⟨mass_nonneg (near_subset.trans sub) (h.bounded bw),
    mass_bound (near_subset.trans sub) (h.bounded bw)⟩

lemma Law.Safe.drop_bound (h : P.Safe G) (bw : Bounded B w M) (sub : U ⊆ B) (z : V) :
    mass U w - mass U (P.row G w z) ≤ (deg G U z : ℝ) * (2*M) := by
  have g : mass U w ≤ mass U (P.raised G w) :=
    sum_le_sum fun u hu => (h.gain (sub hu) (bw _ (sub hu)).1).1
  rw [P.loss_eq]
  linarith only [g,(h.loss_bound bw sub z).2]

lemma Law.Light.rise_bound (h : P.Light G n D M) (safe : P.Safe G) (bw : Bounded B w M)
    (sub : U ⊆ B) (z : V) :
    mass U (P.row G w z) - mass U w ≤ (8*D/n) * mass U w := by
  have g : mass U (P.raised G w) ≤ (1 + 8*D/n) * mass U w := by
    unfold mass
    rw [Finset.mul_sum]
    exact sum_le_sum fun u hu => h.gain safe (sub hu) (bw _ (sub hu)).1
  rw [P.loss_eq]
  linarith only [g,(safe.loss_bound bw sub z).1]

#print axioms Law.Light.row_bound
#print axioms Law.Safe.drop_bound
#print axioms Law.Light.rise_bound
end Bounds567.Packing
