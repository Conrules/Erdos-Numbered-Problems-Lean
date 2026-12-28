import ErdosGraph3.CubeRateMoments

/-!
# A dual test valid in all dimensions

Suppose every m-direction rule has at least z+s(d−p)
off-diagonal square mass at density d, with s nonnegative.
Then z ≤ m(m−1) times the limiting profile at p. This step
uses the finite sampling identities, with no asymptotic loss.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rate

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

variable {z : ℝ}

def off (g : Rules (Fin m)) := area g - mass g

def Supports (m : ℕ) (p z s : ℝ) :=
  ∀ g : Rules (Fin m), Blind univ g → z + s*(density g - p) ≤ off g

theorem sample_transfer (hm : 0 < m) (h : Supports m p z s)
    [NeZero n] (b : Blind univ f) :
    z + s*(density f - p) ≤ m*((m:ℝ)-1)*value f := by
  let L := flat (Fin m → Fin n)
  have u := L.mono fun a => (uniform _).mono fun y =>
    h (pull f a y) (pull_blind a b y)
  unfold density off at u
  simp only [div_eq_mul_inv,(uniform _).add,(uniform _).sub,(uniform _).const,
    (uniform _).left,(uniform _).right,L,(flat _).add,(flat _).sub,(flat _).const,
    (flat _).left,(flat _).right,sampled_edge m f,sampled_area m b] at u
  rw [mul_comm (m:ℝ) (density f),mul_assoc,mul_inv_cancel₀ (by positivity : (m:ℝ) ≠ 0),
    mul_one] at u
  linarith only [u]

theorem transfer (hm : 0 < m) (hp : p ≤ 1) (hs : 0 ≤ s) (h : Supports m p z s) :
    z ≤ m*((m:ℝ)-1)*profile p := by
  have u (q : ℝ) (e : q ∈ models p) : z ≤ m*((m:ℝ)-1)*q := by
    obtain ⟨n,f,hn,b,v,w⟩ := e
    let _ : NeZero n := ⟨hn.ne'⟩
    have t : p ≤ density f := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr v
    have d : value f ≤ q := (div_le_iff₀ (by positivity : (0:ℝ) < n^2)).mpr w
    have a := mul_nonneg hs (sub_nonneg.mpr t)
    have c : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact (le_add_of_nonneg_right a).trans ((sample_transfer hm h b).trans
      (mul_le_mul_of_nonneg_left d (mul_nonneg (by positivity) (sub_nonneg.mpr c))))
  rcases (show 1 ≤ m from hm).eq_or_lt with e|e
  · subst m
    simpa using u 1 (one_mem hp)
  have c : (1:ℝ) < m := by exact_mod_cast e
  have v := mul_pos (by positivity : (0:ℝ) < m) (sub_pos.mpr c)
  apply (div_le_iff₀' v).mp
  exact le_csInf (inhabited hp) fun q w => (div_le_iff₀' v).mpr (u q w)

end Rate

#print axioms Rate.sample_transfer
#print axioms Rate.transfer
end Bounds86
