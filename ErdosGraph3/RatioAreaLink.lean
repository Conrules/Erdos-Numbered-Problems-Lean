import ErdosGraph3.RatioAreaComparison

/-!
# A density hypothesis connecting Erdős 77 and 627

With the planar density hypothesis on the diagonal profile, the
existence questions are equivalent. Given a diagonal limit, the
hypothesis is necessary and sufficient for the corresponding value
of the chromatic limit. Compare Araujo, Filipe and Miyazaki,
arXiv:2512.16062, for a sufficient pointwise comparison.
-/

noncomputable section
namespace Bounds627.Area
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ} {H : ℕ → ℝ}

theorem same (h : Rare diagonal) :
    Tendsto (Mesh.slope P) atTop (𝓝 r) ↔
    Tendsto (Mesh.slope RamseyGaps.diag) atTop (𝓝 r) := by
  have g := comparison.mp h
  constructor
  · intro t
    have l := t.sub g
    rw [sub_zero] at l
    refine l.congr fun k => ?_
    simp only [excess,sub_sub_cancel]
  intro t
  have l := g.add t
  rw [zero_add] at l
  refine l.congr fun k => ?_
  simp only [excess,sub_add_cancel]

theorem matching (a : 0 ≤ r) (h : Rare diagonal) :
    Tendsto Scale.normalized atTop (𝓝 ((r/log 2)^2)) ↔
    Tendsto (fun n : ℕ => (RamseyGaps.diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (exp r)) :=
  (Scale.fixed a).trans ((same h).trans (Mesh.root_iff Inverse.diagonal).symm)

theorem necessary (a : 0 ≤ r)
    (h : Tendsto (fun n : ℕ => (RamseyGaps.diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (exp r))) :
    Tendsto Scale.normalized atTop (𝓝 ((r/log 2)^2)) ↔ Rare diagonal := by
  refine ⟨fun g => ?_,fun q => (matching a q).mpr h⟩
  have t := (Scale.fixed a).mp g
  have l := t.sub ((Mesh.root_iff Inverse.diagonal).mp h)
  rw [sub_self] at l
  exact comparison.mpr l

theorem link (h : Rare diagonal) :
    (∃ L : ℝ, Tendsto Scale.normalized atTop (𝓝 L)) ↔
    ∃ t : ℝ, Tendsto (fun n : ℕ =>
      (RamseyGaps.diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 t) := by
  refine Scale.existence.trans ?_
  constructor
  · rintro ⟨r,g⟩
    exact ⟨_,(Mesh.root_iff Inverse.diagonal).mpr ((same h).mp g)⟩
  rintro ⟨t,g⟩
  have e := Inverse.limit_lower Inverse.diagonal le_rfl (by norm_num) g
  have v : 0 < t := lt_of_lt_of_le (exp_pos _) e
  exact ⟨log t,(same h).mpr ((Mesh.root_iff Inverse.diagonal).mp (by rwa [exp_log v]))⟩
#print axioms same
#print axioms matching
#print axioms necessary
#print axioms link
end Bounds627.Area
