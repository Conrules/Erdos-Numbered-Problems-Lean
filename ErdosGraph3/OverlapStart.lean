import ErdosGraph3.OverlapLedger

/-!
# Initialization and available sites

At the start all new tests equal one. At any later step with the same
budget, the occupied-set test forces at least half of the original mass
to be available on unused sites.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a K : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

lemma Ledger.start (H : SimpleGraph W) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (f : W → V) (sz : #R ≤ t) :
    Ledger H G B n D J M a t ∅ R f (fun _ _ => 1) := by
  constructor
  · constructor <;> simp
  · intro y _
    constructor
    · intro u _
      simp [deg,near]
    · simp
  · have np := host.pos
    calc
      _ ≤ ∑ _y ∈ R, (n+2+t) := by
        apply sum_le_sum
        intro y _
        have p : occupation H ∅ n D J M a f (fun _ _ => 1) y = 1 := by
          simp [occupation,spent,credit,visits,mass,deg,near]
        have c : ∀ v, watch H ∅ B n D J M a (fun _ _ => 1) y v = 1 := by
          intro v
          simp [watch,pairPrice,deg,near,joint,overlap,mass,host.size]
        simp only [invoice,c,p,sum_const,nsmul_eq_mul,mul_one]
        rw [show deg H ∅ y = 0 by simp [deg,near]]
        linarith only [initial_price host q.single, Nat.cast_le (α := ℝ) |>.mpr sz]
      _ = (#R:ℝ)*(n+2+t) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) (by positivity)

lemma Ledger.kept (s : Ledger H G B n D J M a t T R f w)
    (host : Host G B n D J) (q : Capacity n D J M a K d t)
    (sz : #T ≤ t) (hx : x ∈ R) (lo : deg H T x ≤ d) (cap : visits H T x ≤ K) :
    n/2 ≤ mass (B \ T.image f) (w x) := by
  have e := spent_limit host q lo (credit_le host q sz cap) (s.parts hx).2.1
  have p : mass (B \ T.image f) (w x) + mass (T.image f) (w x) = mass B (w x) :=
    Finset.sum_sdiff s.placed.sub
  linarith only [p,e,(s.bal host q hx lo).1]

#print axioms Ledger.start
#print axioms Ledger.kept
end Bounds567.Packing
