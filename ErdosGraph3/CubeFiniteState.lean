import ErdosGraph3.CubeStateLimit
import Mathlib.Data.Fintype.EquivFin

/-!
# Arbitrary outputs of bounded-degree sums over finite monoids

Every finite additive commutative monoid has a discrete separation
for which edges decided by the state have no unstable inputs.
One instance permits an arbitrary Boolean function of any fixed
number of low-degree polynomials modulo any fixed positive integer.
The modulus, number of polynomials, and degrees can all be chosen
before the ambient dimension tends to infinity.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter
variable {M : Type} [AddCommMonoid M] {k n : ℕ} {H : Graph n}

def discrete (M : Type) [AddCommMonoid M] [Fintype M] : Gauge M where
  gap a b := if a = b then 0 else 1
  refl _ := if_pos rfl
  add a b c d := by
    by_cases h : a = c
    · subst c
      by_cases e : b = d
      · subst d
        simp
      · simp only [if_neg e]
        split <;> norm_num
    · rw [if_neg h]
      split_ifs <;> norm_num
  mesh r hr := ⟨Fintype.card M,Fintype.equivFin M,fun a b h => by
    rw [(Fintype.equivFin M).injective h,if_pos rfl]
    exact hr.le⟩

/-- Each edge decision may be an arbitrary function, depending on
the direction, of a weighted sum of positive monomials. -/
def StateRule (M : Type) [AddCommMonoid M] (k : ℕ) (H : Graph n) :=
  ∃ (a : ArrayOf (Fin n) M) (read : Fin n → M → ZMod 2),
    (∀ i, ∀ s : Finset (Fin n), i ∉ s → k < s.card → a i s = 0) ∧
    ∀ i x, edgeRule H i x = read i (state univ a i x)

variable [Fintype M]

theorem StateRule.regular (h : StateRule M k H) {γ : ℝ} (hg : 0 ≤ γ) :
    (discrete M).Regular k (1/2) γ H := by
  obtain ⟨a,read,u,e⟩ := h
  refine ⟨a,fun _ _ => False,?_,?_,?_⟩
  · intro i _ b _ c _ g s _ ni nb nc t
    have p := u i (insert b s) (by simp [ni,g.ne.1.symm])
      (by rw [card_insert_of_notMem nb]; omega)
    have q := u i (insert c s) (by simp [ni,g.ne.2.symm])
      (by rw [card_insert_of_notMem nc]; omega)
    rw [p,q,Gauge.refl]
  · intro i _ b _ c _ _ x _ _ _ _ w
    have p : state univ a i (insert b x) = state univ a i (insert c x) := by
      by_contra t
      norm_num [discrete,t] at w
    rw [e,e,p]
  · simp only [risk,ind,if_false,(uniform _).const,sum_const_zero]
    positivity

theorem erdos_86_finite_states (M : Type) [AddCommMonoid M] [Fintype M]
    (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H K : SimpleGraph (Fin n → Bool),
        H ≤ cube n → K ≤ cube n → StateRule M k K →
        (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
        (edits H K : ℝ) ≤ δ * n * 2^(n-1) →
        η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨γ,hγ,u⟩ := erdos_86_additive k ε he
  obtain ⟨δ,η,a,b,t⟩ := u M (discrete M) (1/2) (by norm_num)
  refine ⟨δ,η,a,b,?_⟩
  filter_upwards [t] with _ x H K h g z
  exact x H K h g (z.regular hγ.le)

theorem erdos_86_state_rule (M : Type) [AddCommMonoid M] [Fintype M]
    (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → StateRule M k H →
      (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  obtain ⟨δ,η,hδ,_,t⟩ := erdos_86_finite_states M k ε he
  filter_upwards [t] with n v H h z b
  exact (v H H h h z b (by rw [edits_zero,Nat.cast_zero]; positivity)).2

/-- Arbitrary postprocessing of a fixed number of polynomial residues,
including moduli that are neither prime nor powers of two. -/
theorem erdos_86_mod (q : ℕ) [NeZero q] (s k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → StateRule (Fin s → ZMod q) k H →
      (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H :=
  erdos_86_state_rule _ k ε he

#print axioms StateRule.regular
#print axioms erdos_86_finite_states
#print axioms erdos_86_mod
end Bounds86
