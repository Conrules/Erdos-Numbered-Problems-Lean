import ErdosGraph3.CubeSecond

/-!
# A face estimate with explicit prices for three effects

Edits are paid for at price (2/t-2)N. Boundary inputs cost the
terminal face factor. Only the square count uses the full Ramsey
dimension. The reference may be chosen separately on each set
of axes and may vary with the exterior bits.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {M : Type*} [AddCommMonoid M] {D : Gauge M} {k N B m : ℕ} {θ ρ r : ℝ}
  {V : Type} [LinearOrder V] [Fintype V] {I J : Finset V}
  {f g : Rules V} {bad : ArrayOf V Prop}

theorem defect_self (J : Finset V) (f : Rules V) :
    (uniform V).E (fun x => ind (somewhere J (defect J f f) x)) ≤
      2^J.card * pairs (sqRate f) J := by
  have v := defect_total J f f
  have t (i : V) : err f f i = 0 := by simp [err,ind,(uniform V).const]
  simp only [t,sum_const_zero,zero_add] at v
  exact (face_union _ _).trans (mul_le_mul_of_nonneg_left v (by positivity))

theorem Gauge.Second.face (e : D.Second θ ρ N B k m r)
    (ha : 0 < θ) (hb : 2*θ ≤ 1) (size : J.card = m) (h : Blind J f)
    (c : Blind J g) (s : D.Local ρ k r J g bad) :
    (∑ i ∈ J, account θ N B f g bad i) ≤
      allowance k * J.card + penalty N m * pairs (sqRate f) J := by
  have step (x : Finset V) :
      (∑ i ∈ J, account θ N B (pin J f x) (pin J g x) (pinBad J bad x) i) ≤
        allowance k * J.card + (N : ℝ) * J.card * ind (somewhere J (defect J f f) x) := by
    by_cases t : somewhere J (defect J f f) x
    · rw [ind,if_pos t,mul_one]
      have w := sum_le_sum (s := J) (fun i _ =>
        account_le ha hb N B (pin J f x) (pin J g x) (pinBad J bad x) i)
      rw [sum_const,nsmul_eq_mul,mul_comm] at w
      exact w.trans (le_add_of_nonneg_left (mul_nonneg (allowance_nn k) (Nat.cast_nonneg _)))
    · rw [ind,if_neg t,mul_zero,add_zero]
      obtain ⟨_,l,v⟩ := s x
      exact e size l v (h.pin Subset.rfl x) (c.pin Subset.rfl x) (no_defect t).2
  have w := (uniform V).mono step
  rw [mean_account,(uniform V).add,(uniform V).const,(uniform V).left] at w
  rw [penalty,←size,mul_assoc ((N : ℝ)*J.card)]
  exact w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (defect_self J f) (by positivity)))

theorem Gauge.Second.total (e : D.Second θ ρ N B k m r)
    (ha : 0 < θ) (hb : 2*θ ≤ 1) (pm : 2 ≤ m) (l : m ≤ I.card)
    (h : Blind I f) (c : Blind I g)
    (s : ∀ J ⊆ I, J.card = m → D.Local ρ k r J g bad) :
    (I.card - (1 : ℝ)) * ((N : ℝ) * (∑ i ∈ I, bias f i) - I.card * (2*N*θ)
      - price θ N * (∑ i ∈ I, err f g i) - penalty N B * (∑ i ∈ I, risk bad i)
      - allowance k * I.card) ≤
      (m - (1 : ℝ)) * penalty N m * pairs (sqRate f) I := by
  let z (i : V) := account θ N B f g bad i - allowance k
  let q (i j : V) := penalty N m * sqRate f i j
  have ev (J : Finset V) : ∑ i ∈ J, z i =
      (∑ i ∈ J, account θ N B f g bad i) - allowance k * J.card := by
    simp only [z,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (allowance k)]
  have eq (J : Finset V) : pairs q J = penalty N m * pairs (sqRate f) J := by
    simp only [q,pairs,mul_sum]
  have step (J : Finset V) (u : J ⊆ I) (v : J.card = m) :
      (∑ i ∈ J, z i) ≤ pairs q J := by
    have w := e.face ha hb v (fun i hi => h i (u hi)) (fun i hi => c i (u hi)) (s J u v)
    rw [ev,eq]
    linarith only [w]
  have t := average_pairs z (q := q) (fun i => by simp [q]) pm l step
  rw [ev,account_sum,eq,← mul_assoc ((m : ℝ)-1)] at t
  exact t

#print axioms Gauge.Second.face
#print axioms Gauge.Second.total
end Bounds86
