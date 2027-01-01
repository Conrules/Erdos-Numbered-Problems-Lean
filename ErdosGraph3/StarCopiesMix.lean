import ErdosGraph3.StarCopiesCharge

/-!
# Charging every internal node the same amount

The two blocks need not be of the same size. We require only
that each block doubled fits within the n+1 positions of the
whole-list test. The two children use a common tolerance.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Finset I}
  {S : I → Law X} {F : I → X → V → ℝ}

theorem Suite.mix (t : Suite μ S F n L b H) (h : 0 < q) (v : 0 < b)
    (y : price q n L b R ≤ H) (g : Disjoint E D) (j : E.card+E.card ≤ n+1)
    (k : D.card+D.card ≤ n+1) (m : ℕ) :
    mass μ S F (E ∪ D) b (radius q (m+1) b) ≤
      mass μ S F E b (radius q m b) + mass μ S F D b (radius q m b) +
      4*exp (-margin n R) := by
  have u := v.le.trans (room h v.le m)
  have c : b ≤ extra q (radius q m b) b := le_add_of_nonneg_right (div_nonneg u h.le)
  have z := Star.merge (order_odd q n R) u (v.trans_le c) (exp_pos _).le
    (t.lower E) (t.lower D)
    (relax (t.bound v (by omega)) c)
    (relax (t.bound v j) c)
    (relax (t.bound v k) c)
    (gate μ F E b) (gate μ F D b)
  exact (pull μ S F g (advance h v.le m) b).trans
    (z.trans (add_le_add le_rfl (charge h u v t.logcap y)))

lemma singleton_mass (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ)
    (e : E.card = 1) (u : b ≤ a) : mass μ S F E b a = 0 := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp e
  have l : ∀ x, ¬bad μ F {i} b a x := by
    rintro x ⟨j,k⟩
    have y := j i (mem_singleton_self i)
    have g : block F {i} x = F i (x i) := by funext w; simp [block]
    unfold z at k
    rw [g] at k
    exact k.not_ge ((sub_le_sub_left u _).trans y)
  rw [mass,pr,avg_never _ _ l]

#print axioms Suite.mix
#print axioms singleton_mass
end Bounds562.Star.Copies
