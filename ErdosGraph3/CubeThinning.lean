import ErdosGraph3.CubeMesh

/-!
# Choosing a face before fixing its exterior bits

An input tolerance r/(2·2^|I|) and a mesh of diameter r/2 suffice
to produce tolerance r after one restriction. Size is controlled by
finite Ramsey numbers, independently of the ambient type.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V M : Type*} [LinearOrder V] [AddCommMonoid M] {D : Gauge M}
  {I J : Finset V} {a : ArrayOf V M} {k c m : ℕ} {r : ℝ}

def needShades (k c m : ℕ) := cost (Fintype.card (Shades k c)) (k+2) m

theorem mesh_set {p : M → Fin c} (hr : 0 < r)
    (small : ∀ u v, p u = p v → D.gap u v ≤ r/2)
    (h : D.Layer (k+1) (r/2 / 2^I.card) I a)
    (b : J ⊆ I) (l : needShades k c m ≤ J.card) :
    ∃ U ⊆ J, U.card = m ∧ ∀ x, D.Layer k r U (stateFace I U x a) := by
  obtain ⟨R,u,w,z,e⟩ := finite_ramsey (k+2) m J l (shades k p a)
  obtain ⟨U,t,d⟩ := exists_subset_card_eq w
  have g : MonoOn (k+2) (shades k p a) U z := fun T hT => e T (hT.trans t)
  refine ⟨U,t.trans u,d,fun x => ?_⟩
  have y := mesh_step small (t.trans (u.trans b)) g h (by positivity) (by positivity) x
  rwa [mul_div_cancel₀ _ (by positivity : (2 : ℝ)^I.card ≠ 0),add_halves] at y

omit [LinearOrder V] in
/-- Large total score implies many scores strictly above the previous
benchmark. The threshold M need not be positive. -/
theorem many_large {b : V → ℝ} {N M : ℕ} {p : ℝ}
    (top : ∀ i ∈ I, b i ≤ N) (pos : 0 ≤ p) (size : N * M ≤ I.card)
    (high : (p+1)*I.card < ∑ i ∈ I, b i) : M ≤ (I.filter fun i => p < b i).card := by
  by_contra! t
  have e (i : V) (hi : i ∈ I) : b i ≤ p + (if p < b i then (N : ℝ) else 0) := by
    split
    · exact (top i hi).trans (le_add_of_nonneg_left pos)
    · linarith
  have u := sum_le_sum e
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at u
  have y := Nat.le_trans (Nat.mul_le_mul_left N t.le) size
  have z : (N : ℝ) * (I.filter fun i => p < b i).card ≤ I.card := by exact_mod_cast y
  linarith only [high,u,z]

#print axioms mesh_set
#print axioms many_large
end Bounds86
