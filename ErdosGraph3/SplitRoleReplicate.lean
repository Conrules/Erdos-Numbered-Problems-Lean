import ErdosGraph3.SplitRoleAverage
import ErdosGraph3.SplitRoleWeighted

/-!
# Simultaneous replication with cubic loss

Here are the pointwise implications of comparison tests in the
setting of Section 8.2 of Alweiss, Hexagon 2612.02598v2. With R roles
and N tags the loss factor is at most (1+R+N)^3. This result allows
signed scores. The tests must still be justified on a large event.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {I : Type*} {T : I → Type*} [∀ i, Fintype (T i)] {J : Type*}

variable [Fintype I] {S : Finset J} {a : J → Scope T} {v : J → ℝ}
  {s : Finset I} {L B t Z : ℝ}

def price (T : I → Type*) [∀ i, Fintype (T i)] (s : Finset I) : ℝ :=
  (1 + ∑ i ∈ s, (1 + (Fintype.card (T i):ℝ)))^3

theorem extrapolate (r : ∀ i, T i)
    (low : ∀ u ⊆ s, u.card ≤ 3 → ∀ q, L ≤ score S a v q u)
    (pos : 0 ≤ Z) (floor : ∀ j ∈ S, -Z ≤ v j) (full : ∑ j ∈ S, v j ≤ B) :
    |score S a v r s - L| ≤ price T s * (B + S.card * Z - L) := by
  have p := low ∅ (empty_subset _) (by simp) r
  rw [score_empty] at p
  have g : 0 ≤ B + S.card * Z - L := by
    exact sub_nonneg.mpr ((p.trans full).trans (le_add_of_nonneg_right (by positivity)))
  apply ((degree S a v r).center L).weighted (w := fun i => (Fintype.card (T i):ℝ))
    g (by intros; positivity)
  intro u hu n
  have m := low u hu n
  rw [abs_of_nonneg (sub_nonneg.mpr (m r))]
  exact selected r m (keep_bound pos floor full a u)

theorem replicate (r : ∀ i, T i)
    (low : ∀ u : Finset I, u.card ≤ 3 → ∀ q, L ≤ score S a v q u)
    (pos : 0 ≤ Z) (floor : ∀ j ∈ S, -Z ≤ v j) (full : ∑ j ∈ S, v j ≤ B) :
    |score S a v r univ - L| ≤ price T univ * (B + S.card * Z - L) ∧
      ∀ j ∈ S, (a j).multiple.Nonempty → v j + Z ≤ B + S.card * Z - L := by
  refine ⟨extrapolate r (fun u _ => low u) pos floor full,?_⟩
  intro j hj h
  obtain ⟨i,hi⟩ := h
  exact lost r (low {i} (by simp)) pos floor full hj (by simpa using hi)

omit [Fintype I] in
theorem price_eq (T : I → Type*) [∀ i, Fintype (T i)] (s : Finset I) :
    price T s = (1 + s.card + ∑ i ∈ s, (Fintype.card (T i):ℝ))^3 := by
  simp [price,sum_add_distrib,add_assoc]

#print axioms extrapolate
#print axioms replicate
#print axioms price_eq
end Bounds562.Role
