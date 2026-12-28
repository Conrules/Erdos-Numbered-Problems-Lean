import ErdosGraph3.CubeShapeMixture

/-!
# Midpoint convexity of the limiting profile

Choose the two approximating models in a common large
dimension n. One extra selector bit has a cost of at most
2n+1 tests and keeps the required density threshold.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

open Filter

theorem midpoint_finite {r : Rules (Fin n)} (hn : 0 < n) (hp : p ≤ 1) (hq : q ≤ 1)
    (b : Blind univ g) (c : Blind univ r) (u : p*n ≤ mass g) (v : q*n ≤ mass r) :
    profile ((p+q)/2) * n^2 ≤ (area g + area r)/2 + 2*n + 1 := by
  let D := plan hn (show 0 < 1 by decide) (by omega : n*1 ≤ n+1)
  have e : D.spare.card = 1 := by rw [D.spare_size]; omega
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < D.spare.card by omega)
  have s : (p+q)/2*((n+1:ℕ):ℝ) ≤ mass (D.glue t g r) := by
    rw [Plan.glue_mass (by decide) ht,e,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    linarith only [hp,hq,u,v]
  have a := (test (Nat.succ_pos n) (Plan.glue_blind ht b c) s).trans
    (Plan.glue_area (by decide) ht g r)
  push_cast at a
  have z := profile_nn (show (p+q)/2 ≤ 1 by linarith only [hp,hq])
  linarith only [a,mul_nonneg z (by positivity : (0:ℝ) ≤ 2*n+1)]

theorem midpoint (hp : p ≤ 1) (hq : q ≤ 1) :
    profile ((p+q)/2) ≤ (profile p + profile q)/2 := by
  by_contra! h
  let ε := (profile ((p+q)/2) - (profile p + profile q)/2) / 3
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨a,ha,u⟩ := approximate hp (lt_add_of_pos_right _ he)
  obtain ⟨b,_,v⟩ := approximate hq (lt_add_of_pos_right _ he)
  obtain ⟨n,hn,hn',e⟩ := ((eventually_ge_atTop a).and
    ((eventually_ge_atTop b).and (large ((a:ℝ)+b+3) he))).exists
  obtain ⟨f,hf,s,w⟩ := u n hn
  obtain ⟨g,hg,t,y⟩ := v n hn'
  have pos := ha.trans_le hn
  have t' := midpoint_finite pos hp hq hf hg s t
  have k : (1:ℝ) ≤ n := by exact_mod_cast pos
  have l := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) n)
  have j : 0 < ε*n^2 := by positivity
  have r := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)
  dsimp [ε] at w y j r l
  linarith only [t',w,y,j,r,l,k]

end Shape

#print axioms Shape.midpoint_finite
#print axioms Shape.midpoint
end Bounds86
