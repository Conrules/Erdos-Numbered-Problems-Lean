import ErdosGraph3.CubeLayerLoss
import ErdosGraph3.CubeCharge

/-!
# Signed parallel pairs at a fixed weight

A row entry counts pairs of present edges minus pairs of missing
edges, on squares with the two prescribed axes and base weight.
Averaging over an arbitrary witness set costs one absolute spin
average. A row with no witnesses has the trivial payment.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

variable {V : Type*} [LinearOrder V] {B : Finset V} {i j : V} {k : ℕ}

def atWeight (k : ℕ) (x : Finset V) := x.card = k

theorem payment (f : Rules V) (k : ℕ) (i : V) (B x : Finset V) :
    (B.card : ℝ) * (tag k x * lower f i x) ≤
      B.card * cost k i B x + 2 * ∑ a ∈ B, vote (atWeight k) a x * lower f i x := by
  by_cases hi : i ∈ x
  · simp [cost,lower,hi]
  by_cases hb : B.card = 0
  · simp [card_eq_zero.mp hb]
  let p := ind (x.card = k)
  let q := ind (x.card-1 = k)
  have v : 2 * (∑ a ∈ B, vote (atWeight k) a x) =
      (B.card : ℝ) * tag k x + (q-p) * totalSpin B x :=
    vote_identity (q := x.card-1 = k) (fun a _ ha => by
      simp only [atWeight,card_erase_of_mem ha])
  have t : |q-p| ≤ tag k x := by
    change |q-p| ≤ p+q
    have u : 0 ≤ p := ind_nn _
    have w : 0 ≤ q := ind_nn _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have w : -((q-p) * totalSpin B x * lower f i x) ≤ (B.card : ℝ) * cost k i B x := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,cost,if_neg hi,loss,if_neg hb,
      ← mul_div_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb)]
    exact (mul_le_of_le_one_right (by positivity) (lower_abs f i x)).trans
      (mul_le_mul_of_nonneg_right t (abs_nonneg _))
  rw [← sum_mul,← mul_assoc (2 : ℝ),v]
  linarith only [w]

variable [Fintype V] {f : Rules V} {I : Finset V}

def piece (f : Rules V) (k : ℕ) (i : V) :=
  (uniform V).E (fun x => tag k x * lower f i x)

def entry (f : Rules V) (k : ℕ) (i j : V) :=
  2 * (uniform V).E (fun x => vote (atWeight k) j x * lower f i x)

theorem piece_sum (b : Blind I f) (hi : i ∈ I) :
    (∑ k ∈ range (Fintype.card V+1), piece f k i) = bias f i := by
  rw [← lower_mean b hi,← (uniform V).left]
  unfold piece
  rw [← mean_sum _ (fun k x => tag k x * lower f i x)]
  exact (uniform V).congr fun x => by rw [← sum_mul,tag_sum]

theorem row (f : Rules V) (k : ℕ) (i : V) (B : Finset V) :
    (B.card : ℝ) * piece f k i ≤
      B.card * (uniform V).E (cost k i B) + ∑ j ∈ B, entry f k i j := by
  have h := (uniform V).mono (payment f k i B)
  rw [(uniform V).left,(uniform V).add,(uniform V).left,(uniform V).left,
    mean_sum B (fun a x => vote (atWeight k) a x * lower f i x),mul_sum] at h
  exact h

theorem empty (f : Rules V) (k : ℕ) (i : V) :
    piece f k i ≤ (uniform V).E (cost k i ∅) := by
  apply (uniform V).mono
  intro x
  by_cases a : i ∈ x
  · simp [cost,lower,a]
  · simp only [cost,lower,if_neg a,loss,card_empty,if_true,mul_one]
    exact mul_le_of_le_one_right (tag_nn _ _) (sign_le _)

def Blocked (f : Rules V) (k : ℕ) (i j : V) :=
  ∀ x : Finset V, i ∉ x → j ∉ x → x.card = k → f i x = 1 → f i (insert j x) = 1 → False

theorem Blocked.entry_nonpos (u : Blocked f k i j) (ne : i ≠ j) : entry f k i j ≤ 0 := by
  have h := selected f ne.symm (atWeight k) (fun _ => False)
    (fun x c v w => u x w c v)
  simp only [ind,if_false,(uniform V).const,mul_zero] at h
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h

end Layer

#print axioms Layer.piece_sum
#print axioms Layer.row
#print axioms Layer.Blocked.entry_nonpos
end Bounds86
