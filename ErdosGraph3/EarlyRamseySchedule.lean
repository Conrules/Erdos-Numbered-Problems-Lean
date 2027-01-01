import ErdosGraph3.EarlyRamseyConfig

/-!
# Specializing a prefix to one path of budgets

The same family is used for every level of this path. Precision
also covers the actual clique sizes j+i in the shortened recursion.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {s i j n q C N t : ℕ} {L R D H : ℝ} {P : Plan s L}

def Config.plan (v : Config C s j n t) : Plan s (cap C t (depth C n t s)) where
  radius i := radius C (depth C n t s) (i+1)
  depth := depth C n t
  added i := extra C n t (depth C n t i)
  shift i := changeCost C t (depth C n t s) (height C t (depth C n t s))
    (radius C (depth C n t s) (s+1)) (radius C (depth C n t s) (i+1))
  H := height C t (depth C n t s)
  δ := err t
  cap := by have := v.cost; unfold cap; positivity
  nonneg := err_pos t
  start := start_bound (by have := v.large; omega) v.big.1
  cost i _ := by
    have a := v.big.1
    exact le_trans (b := (t:ℝ)) (by exact_mod_cast (show 1 ≤ t by omega))
      (depth_t (by have := v.large; omega) (by omega))
  laws i _ := radius_one _ _ (by linarith only [v.cost])
  pos i _ := by unfold extra depth; positivity
  law_step i _ := v.move i
  weight_step i _ := depth_step v.large (by have := v.big; omega)
  error_step _ e := v.error e (by omega)

lemma Config.precise (v : Config C s j n t) : Precision v.plan j :=
  fun _ e => v.error e (by omega)

lemma Config.radius_bound (v : Config C s j n t) (i : ℕ) :
    (t:ℝ) ≤ v.plan.radius i := by
  have b : 1 ≤ depth C n t s := by linarith only [v.cost]
  have a : 1 ≤ width C := by unfold width; omega
  have k := pow_le_pow_right₀ b a
  rw [pow_one] at k
  have m := pow_le_pow_right₀ (b.trans k) (show 1 ≤ i+1 by omega)
  rw [pow_one] at m
  exact v.high.trans (k.trans m)

theorem Config.cuts (v : Config C s j n t) (z : Prefix C s j) (u : n ≤ N)
    {c : Finset (Fin N) → Bool} (b : Step.Avoid c 3 n false) (a : Step.Avoid c 3 n true) :
    ∃ F : Family (Fin N) (cap C t (depth C n t s)), Cuts F c v.plan j n (n^s) := by
  obtain rfl := v.top
  have l : 1 ≤ depth C (2^(j+s)) t s := by linarith only [v.cost]
  obtain ⟨F,w⟩ := z u c b a v.shift l (l.trans (height_le C t l)) (radius_one C (s+1) l)
  refine ⟨F,?_⟩
  intro i e μ Γ g
  exact w i e μ Γ g (v.plan.cost i e.le)
    (depth_incr (by have := v.large; omega) e.le) (v.plan.laws i e.le)
    (radius_le C l (by omega : i+1 ≤ s+1))

theorem Config.bounds (v : Config C s j n t) (z : Prefix C s j) (u : n ≤ N)
    (h : 4*exp (v.plan.radius s) ≤ N) : Bounds562.R 3 n ≤ N := by
  rw [upper]
  intro c
  by_contra f
  have av : ∀ y, Step.Avoid c 3 n y := fun y S h w => f ⟨S,h,y,w⟩
  obtain ⟨F,k⟩ := v.cuts z u (av false) (av true)
  have np : 1 ≤ n := by have := v.large; omega
  have r : (t:ℝ) ≤ v.plan.depth 0 := depth_t np (by have := v.big; omega)
  exact finish_early np v.top u k v.precise (av false) (av true) h
    (v.terminal.trans r) (v.terminal.trans (v.radius_bound 0)) v.small

#print axioms Config.cuts
#print axioms Config.bounds
end Bounds562.Early
