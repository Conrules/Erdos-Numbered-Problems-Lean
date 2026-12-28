import ErdosGraph3.CubeSweepPoll

/-!
# Comparing left and right deletions through the pivot

When both side bits are on and the pivot is off, the two
predecessors can be connected through the word with both side
bits off and the pivot on. One leg preserves the old average,
the other the new projection. The cost is measured at two
explicit translates of the original word.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {I B C x : Finset V}
  {f : Rules V} {i j a b : V}

variable {p q : Finset V → ℝ}

def cross (p : Finset V → ℝ) (a b : V) (x : Finset V) :=
  (1+spin a x)*(p (x.erase b)-p x) - (1+spin b x)*(p (x.erase a)-p x)

def gap (p q : Finset V → ℝ) (x : Finset V) := |p x - q x|

theorem bridge (u : Fixed (insert i (post I i)) p)
    (v : Fixed (insert i (pre I i)) q) (ha : a ∈ pre I i) (hb : b ∈ post I i)
    (ni : i ∉ x) (ax : a ∈ x) (bx : b ∈ x) :
    |p (x.erase b) - p (x.erase a)| ≤ gap p q (toggle b x) +
      gap p q (toggle i (toggle a (toggle b x))) := by
  have ne := ((mem_pre.mp ha).2.trans (mem_post.mp hb).2).ne
  let y := (x.erase b).erase a
  have ny : i ∉ y := by simp [y,ni]
  have ay : a ∉ y := by simp [y]
  have by' : b ∉ y := by simp [y]
  have ax' : a ∈ x.erase b := mem_erase.mpr ⟨ne,ax⟩
  have ea : insert a y = x.erase b := insert_erase ax'
  have eb : insert b y = x.erase a := by
    dsimp [y]
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ne.symm,bx⟩)]
  have e := u _ _ (Orbit.swap (mem_insert_of_mem hb) (mem_insert_self _ _) by' ny)
  have d := v _ _ (Orbit.swap (mem_insert_of_mem ha) (mem_insert_self _ _) ay ny)
  rw [ea] at d
  rw [eb] at e
  rw [show toggle b x = x.erase b from if_pos bx,
    show toggle a (x.erase b) = y from if_pos ax']
  change _ ≤ gap p q (x.erase b) + gap p q (toggle i y)
  rw [toggle,if_neg ny,gap,gap,← d,← e,abs_sub_comm (p (x.erase a))]
  exact abs_sub_le _ _ _

theorem cross_point (f : Rules V) (u : Fixed (insert i (post I i)) p)
    (v : Fixed (insert i (pre I i)) q) (ha : a ∈ pre I i) (hb : b ∈ post I i)
    (x : Finset V) :
    cross p a b x * lower f i x ≤ 2*(gap p q (toggle b x) +
      gap p q (toggle i (toggle a (toggle b x)))) := by
  have nn : 0 ≤ 2*(gap p q (toggle b x) + gap p q (toggle i (toggle a (toggle b x)))) :=
    mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  by_cases hi : i ∈ x
  · rw [lower,if_pos hi,mul_zero]
    exact nn
  by_cases ax : a ∈ x
  · by_cases bx : b ∈ x
    · have e : cross p a b x = 2*(p (x.erase b) - p (x.erase a)) := by
        rw [cross,spin,spin,if_pos ax,if_pos bx]
        ring
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (lower_abs f i x)).trans ?_
      rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (bridge u v ha hb hi ax bx) (by norm_num)
    rw [show cross p a b x = 0 by simp [cross,spin,bx],zero_mul]
    exact nn
  rw [show cross p a b x = 0 by simp [cross,spin,ax],zero_mul]
  exact nn

theorem cross_mean [Fintype V] (f : Rules V) (u : Fixed (insert i (post I i)) p)
    (v : Fixed (insert i (pre I i)) q) (ha : a ∈ pre I i) (hb : b ∈ post I i) :
    (uniform V).E (fun x => cross p a b x * lower f i x) ≤ 4 * distance p q := by
  have w := (uniform V).mono (cross_point f u v ha hb)
  rw [(uniform V).left,(uniform V).add,mean_toggle b (gap p q),
    mean_toggle b (fun x => gap p q (toggle i (toggle a x))),
    mean_toggle a (fun x => gap p q (toggle i x)),mean_toggle i (gap p q)] at w
  change _ ≤ 4 * (uniform V).E (gap p q)
  linarith only [w]

end Sweep

#print axioms Sweep.bridge
#print axioms Sweep.cross_point
#print axioms Sweep.cross_mean
end Bounds86
