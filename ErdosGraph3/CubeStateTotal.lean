import ErdosGraph3.CubeStateScore

/-!
# Supersaturation with three explicit error terms

The threshold for unstable outputs depends only on N and the
terminal dimension. It is independent of the mesh scale and of the
sizes of the intermediate coordinate sets. This independence is
useful for real-valued states near a decision boundary.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {M : Type*} [AddCommMonoid M] {D : Gauge M} {k N B m : ℕ} {ρ r : ℝ}
  {V : Type} [LinearOrder V] [Fintype V] {I : Finset V} {a : ArrayOf V M}
  {g : Rules V} {bad : ArrayOf V Prop}

theorem Gauge.Bound.total (e : D.Bound ρ N B k m r) (pm : 2 ≤ m) (l : m ≤ I.card)
    (f : Rules V) (b : Blind I g)
    (s : ∀ J ⊆ I, J.card = m → D.Local ρ k r J g bad) :
    (I.card - (1 : ℝ)) * ((N : ℝ) * (∑ i ∈ I, bias f i) - penalty N B * (∑ i ∈ I, risk bad i)
      - allowance k * I.card - penalty N m * (∑ i ∈ I, err f g i)) ≤
      (m - (1 : ℝ)) * penalty N m * pairs (sqRate f) I := by
  let z (i : V) := credit N B f bad i - allowance k - penalty N m * err f g i
  let q (i j : V) := penalty N m * sqRate f i j
  have ev (J : Finset V) : ∑ i ∈ J, z i =
      (∑ i ∈ J, credit N B f bad i) - allowance k * J.card -
        penalty N m * (∑ i ∈ J, err f g i) := by
    simp only [z,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    ring
  have eq (J : Finset V) : pairs q J = penalty N m * pairs (sqRate f) J := by
    simp only [q,pairs,mul_sum]
  have step (J : Finset V) (u : J ⊆ I) (v : J.card = m) :
      (∑ i ∈ J, z i) ≤ pairs q J := by
    have h := e.face_bound v f (fun i hi => b i (u hi)) (s J u v)
    rw [ev,eq]
    linarith only [h]
  have t := average_pairs z (q := q) (fun i => by simp [q]) pm l step
  rw [ev,credit_sum,eq,← mul_assoc] at t
  exact t

theorem Gauge.Bound.squares (e : D.Bound ρ N B k m r) (pm : 2 ≤ m) (l : m ≤ I.card)
    (f : Rules V) (b : Blind I g) (s : ∀ J ⊆ I, J.card = m → D.Local ρ k r J g bad)
    (density : (12 : ℝ) * I.card ≤ (N : ℝ) * (∑ i ∈ I, bias f i))
    (safe : penalty N B * (∑ i ∈ I, risk bad i) ≤ I.card)
    (close : penalty N m * (∑ i ∈ I, err f g i) ≤ I.card) :
    I.card * (I.card - (1 : ℝ)) ≤
      (m - (1 : ℝ)) * penalty N m * pairs (sqRate f) I := by
  have p : (1 : ℝ) ≤ I.card := by exact_mod_cast (show 1 ≤ I.card by omega)
  refine le_trans ?_ (e.total pm l f b s)
  rw [mul_comm (I.card : ℝ)]
  have g := mul_le_mul_of_nonneg_right (allowance_le k) (Nat.cast_nonneg (α := ℝ) I.card)
  exact mul_le_mul_of_nonneg_left (by linarith only [density,safe,close,g]) (sub_nonneg.mpr p)

#print axioms Gauge.Bound.total
#print axioms Gauge.Bound.squares
end Bounds86
