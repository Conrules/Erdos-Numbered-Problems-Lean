import ErdosGraph3.TriangleWindowsNear

/-!
# A fixed set of simultaneous indices

Use the largest feasible d at scale m to choose a witness k.
The smaller cutoff at floor(k/3) lets us define one set of
indices without making an arbitrary pointwise choice.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

def feasible (n d : ℕ) := 4*d*d ≤ n ∧ 8*(d:ℝ)^3 ≤ L n

def depth (n : ℕ) := Nat.findGreatest (feasible n) n

lemma depth_grows : Tendsto depth atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (4*b*b),
    L_grows.eventually_ge_atTop (8*(b:ℝ)^3)] with n a h t
  exact Nat.le_findGreatest (P := feasible n) a ⟨h,t⟩

lemma depth_mono : Monotone depth := by
  intro a b e
  exact Nat.findGreatest_mono (P := feasible a) (Q := feasible b)
    (fun _ v => ⟨v.1.trans e,v.2.trans (L_mono e)⟩) e

lemma depth_valid (p : 2 ≤ m) : feasible m (depth m) := by
  exact Nat.findGreatest_spec (P := feasible m) (Nat.zero_le m)
    (show feasible m 0 from ⟨by simp,by simpa using (L_pos p).le⟩)

def jointSet : Set ℕ :=
  {k | ∃ d, depth (k/3) ≤ d ∧ benchmark d ≤ gap k ∧ gap k*d ≤ k}

theorem locate (p : 2 ≤ m) (q : 1 ≤ depth m) :
    ∃ k ∈ jointSet, m ≤ k ∧ depth m * (k-m) ≤ 2*m := by
  obtain ⟨s,r⟩ := depth_valid p
  obtain ⟨k,i,j,w,t⟩ := nearby p q s r
  have a : k-m ≤ 2*m :=
    le_trans (Nat.le_mul_of_pos_left _ q) j
  exact ⟨k,⟨_,depth_mono (by omega : k/3 ≤ m),w,t⟩,i,j⟩

#print axioms depth_grows
#print axioms depth_mono
#print axioms depth_valid
#print axioms locate
end Bounds544
