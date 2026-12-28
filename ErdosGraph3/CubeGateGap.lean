import ErdosGraph3.CubeGatePairs

/-!
# Exact optimality and a stability identity for every tournament

The bias deficit times the dimension equals twice the number of
empty gated pairs, minus twice the number of doubly occupied
ones, plus twice the weighted distance to the threshold.
The weight is zero exactly at degree n/2. The identity is
directional, so the upper bound requires no averaging over i.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V]
namespace Tournament
variable (T : Tournament V) (f : Rules V)

def distance (i : V) := (uniform V).E (fun x =>
  |(Fintype.card V : ℝ) - 2*T.deg i x| * ind (f i x ≠ T.optimal i x))

theorem distance_nn (i : V) : 0 ≤ T.distance f i :=
  (uniform V).nnE fun _ => mul_nonneg (abs_nonneg _) (ind_nn _)

theorem gap_point (i : V) (x : Finset V) :
    (Fintype.card V : ℝ) * (sign (T.optimal i x) - sign (f i x)) =
      2 * (T.deg i x * sign (T.optimal i x) - T.deg i x * sign (f i x)) +
      2 * (|(Fintype.card V : ℝ) - 2*T.deg i x| * ind (f i x ≠ T.optimal i x)) := by
  obtain ⟨r,s⟩ := T.degree_threshold i x
  by_cases e : f i x = T.optimal i x
  · simp [e,ind]
  rw [ind,if_pos e]
  by_cases h : T.optimal i x = 1
  · have u : f i x ≠ 1 := by rwa [← h]
    rw [abs_of_nonneg (sub_nonneg.mpr (r h)),sign,if_pos h,sign,if_neg u]
    ring
  · have b : ∀ a b : ZMod 2, a ≠ b → b ≠ 1 → a = 1 := by decide
    rw [abs_of_nonpos (sub_nonpos.mpr (s h)),sign,if_neg h,sign,if_pos (b _ _ e h)]
    ring

theorem gap (i : V) :
    (Fintype.card V : ℝ) * (bias T.optimal i - bias f i) =
      2 * (T.holes f i - T.doubles f i + T.distance f i) := by
  have v := (uniform V).congr (T.gap_point f i)
  rw [(uniform V).left,(uniform V).sub,(uniform V).add,(uniform V).left,(uniform V).left,
    (uniform V).sub,centered,weighted] at v
  unfold bias distance
  linarith only [v]

theorem robust_bias (i : V) :
    (Fintype.card V : ℝ) * (bias f i - bias T.optimal i) ≤ 2 * T.doubles f i := by
  linarith only [T.gap f i,T.holes_nn f i,T.distance_nn f i]

variable {T f}

theorem Respects.best (h : T.Respects f) (i : V) : bias f i ≤ bias T.optimal i := by
  have t := T.robust_bias f i
  rw [T.no_doubles h,mul_zero] at t
  have a : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right t a)

theorem Respects.equality (h : T.Respects f) (i : V)
    (v : bias f i = bias T.optimal i) : T.holes f i = 0 ∧ T.distance f i = 0 := by
  have t := T.gap f i
  rw [T.no_doubles h,v,sub_self,mul_zero] at t
  constructor <;> linarith only [t,T.holes_nn f i,T.distance_nn f i]

end Tournament

#print axioms Tournament.gap
#print axioms Tournament.Respects.best
#print axioms Tournament.Respects.equality
end Bounds86
