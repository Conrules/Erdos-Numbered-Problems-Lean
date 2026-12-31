import ErdosGraph3.GapBiasedStep

/-!
# Positive mass implies a valid colouring

Start with the valid empty colouring and apply the
growth estimate on the desired domain.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

lemma empty_safe (f : System F b d) : safe F ∅ := by
  intro B i j
  have h := f.size B i
  simp [subset_empty.mp j] at h

theorem colourable (f : System F b d) (g : System H c r) (w₀ : 0 ≤ w)
    (u : 4*(d:ℝ) ≤ (w+1/2)^b) (v : 4*(r:ℝ)*w^(c+1) ≤ (w+1/2)^c)
    (S : Finset V) : (valid F H S).Nonempty := by
  have i : ∅ ∈ valid F H ∅ :=
    mem_valid.mpr ⟨le_rfl,empty_safe f,by rw [sdiff_self];exact empty_safe g⟩
  have l : 0 < value F H w ∅ := by
    have m := mono w₀ ∅ (singleton_subset_iff.mpr i)
    have a : mass w (∅ : Finset V) {∅} = 1 := by simp [mass,wt]
    rw [a] at m
    exact zero_lt_one.trans_le m
  have e := growth f g w₀ u v S (empty_subset _)
  have t := lt_of_lt_of_le (mul_pos (by positivity) l) e
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  simp [value,mass,h] at t
#print axioms colourable
end RamseyGaps.Biased
