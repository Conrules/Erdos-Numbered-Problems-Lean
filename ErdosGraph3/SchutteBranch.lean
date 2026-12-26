import ErdosGraph3.SchuttePrice
import ErdosGraph3.SchutteEntropy

/-!
# Constraints on a single branch of the sampling tree

A pool at depth k is the set of common predecessors of at most n-k
vertices. Only the chosen pools have to be nested. Any one additional
vertex also moves a pool down one level.
-/

noncomputable section
namespace Bounds902.Sample
open Finset Real
variable {V : Type*} [Fintype V] {G : V → V → Prop}
    {n k : ℕ} {a b c d : ℝ} {R U : Finset V}

def Pool (G : V → V → Prop) (n k : ℕ) (R : Finset V) : Prop :=
  ∃ E : Finset V, E.card + k ≤ n ∧ R = preds G E

def FloorAt (G : V → V → Prop) (n k : ℕ) (a : ℝ) : Prop :=
  ∀ ⦃R : Finset V⦄, Pool G n k R → a * n ≤ (R.card:ℝ)

theorem floor_one (T : Good G n) : FloorAt G n 1 1 := by
  rintro _ ⟨E,h,rfl⟩
  rw [one_mul]
  exact Nat.cast_le.mpr ((Nat.le_succ _).trans (T.szekeres_base h E rfl))

theorem FloorAt.double (base : FloorAt G n k a) (T : Good G n) :
    FloorAt G n (k+1) (2*a) := by
  rintro _ ⟨E,h,rfl⟩
  have b : Level G (E.card+1) ⌈a*n⌉₊ := by
    intro U hu
    exact Nat.ceil_le.mpr (base ⟨U,by omega,rfl⟩)
  have count := T.double (by omega) b E rfl
  have l : (2:ℝ)*⌈a*n⌉₊+1 ≤ (preds G E).card := by exact_mod_cast count
  linarith only [Nat.le_ceil (a*n),l]

variable [DecidableEq V]
theorem Pool.down (pool : Pool G n (k+1) R) (q : V) : Pool G n k (child G R q) := by
  obtain ⟨E,len,rfl⟩ := pool
  have e := card_insert_le q E
  exact ⟨insert q E,by omega,child_eq G E q⟩

theorem Pool.ready (pool : Pool G n k R) (T : Good G n) (d : ℕ) (le : d ≤ k) :
    Ready G n d R := by
  obtain ⟨E,len,rfl⟩ := pool
  exact Sample.ready T (by omega)

def biases (G : V → V → Prop) (ps : List (Rate × Rate)) (i : ℕ) (x : V) :
    Option (V → Rate) :=
  ps[i]?.map fun r => splitRate (preds G {x}) r.1 r.2

/-- An independent constraint on the size of the next pool. -/
def single (V : Type*) (i : ℕ) (p : Rate) : Comparison V :=
  ⟨i,fun _ _ => none,fun _ _ => p⟩

/-- At the last round the residual sample needs no extra mark. -/
def bottom (G : V → V → Prop) (ps : List (Rate × Rate)) (p : Rate) : Comparison V :=
  ⟨ps.length,biases G ps,fun _ _ => p⟩

namespace Selector
variable (F : Selector G n)

/-- Bias the designated sample by the predecessor selected i+1 rounds later. -/
def paired (ps : List (Rate × Rate)) (i : ℕ) (p q : Rate) : Comparison V :=
  ⟨ps.length,biases G ps,fun tail =>
    splitRate (preds G {F.pick (tail[i]?.getD ∅)}) p q⟩

theorem plain (p : Price a b) (hu : U ∈ R.powersetCard n) :
    Charge (ratio n R (R \ F.next R U) (fun _ => p.rate) U)
      (log (size n R) - ((n:ℝ)*a + ((R.card:ℝ)-(F.next R U).card-n)*b)) := by
  have h := plain_charge p hu (F.remainder hu)
  rw [diff_cast (child_sub _ _ _)] at h
  exact h

theorem inner (p : Price a b) (q : Price c d) (M : Finset V)
    (hu : U ∈ R.powersetCard n) :
    Charge (ratio n R (R \ F.next R U) (splitRate M p.rate q.rate) U)
      (log (size n R) - fee n ((R.card:ℝ)-(F.next R U).card)
        (((R ∩ M).card:ℝ)-(F.next R U ∩ M).card) (U ∩ M).card a b c d) := by
  have h := split_charge p q M hu (F.remainder hu)
  rw [inter_diff_cast (child_sub _ _ _),diff_cast (child_sub _ _ _)] at h
  exact h

theorem path_constraints (T : Good G n) (hn : 1000000000000 ≤ n)
    (cap : Fintype.card V ≤ n*2^n) (pool : Pool G n (k+1) R)
    (cs : List (Comparison V)) (valid : ∀ C ∈ cs, C.delay < k)
    (short : cs.length ≤ 1000) :
    ∃ us, F.Paths k R us ∧ ∀ C ∈ cs, ∀ {z : ℝ},
      Charge (F.score R us C) z → z ≤ 0.6931471809 * n := by
  obtain ⟨us,h,hc⟩ := F.simultaneous (pool.ready T k (Nat.le_succ _)) cs valid
  refine ⟨us,h,?_⟩
  intro C hm z hz
  have bd : (cs.length:ℝ)*Fintype.card V ≤ 1000*(n:ℝ)*2^n := by
    rw [mul_assoc]
    exact_mod_cast Nat.mul_le_mul short cap
  exact hz.2.trans (log_scale hn hz.1 ((hc C hm).trans bd))

end Selector
end Bounds902.Sample
