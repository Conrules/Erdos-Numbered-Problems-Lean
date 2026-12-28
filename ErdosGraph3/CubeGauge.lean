import ErdosGraph3.CubeMean
import ErdosGraph3.CubePolynomial

/-!
# Edge rules read from additive states

Instead of coefficients in the field of order two, take values
in an additive commutative monoid M. A real-valued separation
is compatible with addition and admits finite covers at every
positive scale. No continuity of the Boolean output is assumed
here. Its instability will be accounted for separately.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

structure Gauge (M : Type*) [AddCommMonoid M] where
  gap : M → M → ℝ
  refl : ∀ x, gap x x = 0
  add : ∀ a b c d, gap (a+b) (c+d) ≤ gap a c + gap b d
  mesh : ∀ r : ℝ, 0 < r → ∃ c : ℕ, ∃ col : M → Fin c,
    ∀ u v, col u = col v → gap u v ≤ r

abbrev ArrayOf (V M : Type*) := V → Finset V → M

variable {M V : Type*} [AddCommMonoid M] (D : Gauge M)

theorem Gauge.sum_gap {X : Type*} (s : Finset X) (a b : X → M) :
    D.gap (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, D.gap (a i) (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [D.refl]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact (D.add _ _ _ _).trans (add_le_add le_rfl ih)

variable [LinearOrder V]

def state (I : Finset V) (a : ArrayOf V M) (i : V) (x : Finset V) :=
  ∑ s ∈ (bits I i x).powerset, a i s

def Gauge.Layer (k : ℕ) (r : ℝ) (I : Finset V) (a : ArrayOf V M) :=
  ∀ i ∈ I, ∀ u ∈ I, ∀ v ∈ I, SameSide i u v →
    ∀ s ⊆ I, i ∉ s → u ∉ s → v ∉ s → k ≤ s.card →
      D.gap (a i (insert u s)) (a i (insert v s)) ≤ r

/-- For two nonexceptional words, a sufficiently small change
of state under a same-side swap cannot change the output. -/
def Gauge.Stable (ρ : ℝ) (I : Finset V) (a : ArrayOf V M) (f : Rules V)
    (bad : ArrayOf V Prop) :=
  ∀ i ∈ I, ∀ u ∈ I, ∀ v ∈ I, SameSide i u v →
    ∀ x : Finset V, u ∉ x → v ∉ x → ¬bad i (insert u x) → ¬bad i (insert v x) →
      D.gap (state I a i (insert u x)) (state I a i (insert v x)) ≤ ρ →
      f i (insert u x) = f i (insert v x)

variable {D} {I : Finset V} {a : ArrayOf V M}

theorem state_add {i u : V} (h : u ∈ I) (e : u ≠ i) {x : Finset V} (n : u ∉ x) :
    state I a i (insert u x) = state I a i x +
      ∑ s ∈ (bits I i x).powerset, a i (insert u s) := by
  unfold state
  rw [bits_add h e,sum_powerset_insert (show u ∉ bits I i x by simp [n])]

theorem Gauge.Layer.base {r : ℝ} (hr : 0 ≤ r) (h : D.Layer 0 r I a)
    {i u v : V} (hi : i ∈ I) (hu : u ∈ I) (hv : v ∈ I) (g : SameSide i u v)
    {x : Finset V} (nu : u ∉ x) (nv : v ∉ x) :
    D.gap (state I a i (insert u x)) (state I a i (insert v x)) ≤
      2^I.card * r := by
  rw [state_add hu g.ne.1 nu,state_add hv g.ne.2 nv]
  refine (D.add _ _ _ _).trans ?_
  rw [D.refl,zero_add]
  have e (s : Finset V) (hs : s ∈ (bits I i x).powerset) :
      D.gap (a i (insert u s)) (a i (insert v s)) ≤ r := by
    have t := mem_powerset.mp hs
    exact h i hi u hu v hv g s (fun j hj => (mem_bits.mp (t hj)).2.2)
      (fun z => (mem_bits.mp (t z)).1 rfl)
      (fun z => nu (mem_bits.mp (t z)).2.1)
      (fun z => nv (mem_bits.mp (t z)).2.1) (Nat.zero_le _)
  refine (D.sum_gap _ (fun s => a i (insert u s)) (fun s => a i (insert v s))).trans
    ((sum_le_sum e).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (card_le_card (show bits I i x ⊆ I from fun _ hj => (mem_bits.mp hj).2.2))) hr

#print axioms Gauge.sum_gap
#print axioms Gauge.Layer.base
end Bounds86
