import ErdosGraph3.CubeWindowPack
import ErdosGraph3.CubeWindowMoment

/-!
# Nested windows force an energy increment

When all directions are rich, some smaller window raises the
power of every one of its directions. Otherwise the preceding
packing and second moment estimates contradict each other.
Power is at most one half because the upper endpoints are zero.
The argument uses no Ramsey selection.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

def need (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => N^2 * (2*N^2 + need N m)

def depthLimit (N : ℕ) := need N (N^3/2 + 1)

variable {N : ℕ}

theorem need_bound (h : 2 ≤ N) (d : ℕ) :
    need N d + 4*N^2 ≤ (1 + 4*N^2) * (N^2)^d := by
  induction d with
  | zero => simp [need]
  | succ d ih =>
    rw [need,pow_succ (N^2) d,← mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    have t : 2 ≤ N^2 := by nlinarith
    nlinarith only [Nat.mul_le_mul_right (N^2) t]

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V} {f : Rules V}

theorem half (I : Finset V) (f : Rules V) (i : V) : 2 * power I f i ≤ 1 := by
  have a (x : Finset V) : score I f i x ^ 2 ≤ ind (i ∉ x) := by
    by_cases p : i ∈ x
    · have z : score I f i x = 0 := orbit_zero (fun _ h => orbit_zero
        (fun z hz => show lower f i z = 0 from if_pos hz) (by simp) h) (by simp) p
      simp [p,z,ind]
    · rw [ind,if_pos p]
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (norm I f i x) 2
  have w := half_face i (fun _ => True) (fun _ => Iff.rfl)
  simp only [and_true,(uniform V).const,show ind True = 1 from if_pos trivial] at w
  exact (mul_le_mul_of_nonneg_left ((uniform V).mono a) (by norm_num)).trans_eq w

theorem step (p : 0 < N) (b : Blind I f) (h : Small N I f) (r : Rich N I f)
    {w : ℕ} (l : N^2 * (2*N^2+w) ≤ I.card) :
    ∃ J ⊆ I, J.card = w ∧
      ∀ i ∈ J, 1 < (N : ℝ)^3 * (power J f i - power I f i) := by
  by_contra z
  have a : Available I f N w := by
    intro J u v
    by_contra q
    exact z ⟨J,u,v,fun i hi => lt_of_not_ge (fun g => q ⟨i,hi,g⟩)⟩
  obtain ⟨_,s,_,t,y⟩ := a.pack Subset.rfl l
  exact no_pack p b h r s t y

theorem descent (p : 0 < N) (b : Blind I f) (h : Small N I f) (r : Rich N I f)
    {d : ℕ} (l : need N d ≤ I.card) :
    ∃ i ∈ I, 2*(d : ℝ) ≤ (N : ℝ)^3 * (1 - 2 * power I f i) := by
  induction d generalizing I with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card from l)
    refine ⟨i,hi,?_⟩
    rw [Nat.cast_zero,mul_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (half I f i))
  | succ d ih =>
    obtain ⟨J,u,v,w⟩ := step p b h r (w := need N d) l
    obtain ⟨i,hi,t⟩ := ih (I := J) (fun i hi => b i (u hi)) (h.restrict u) (r.restrict u) v.ge
    refine ⟨i,u hi,?_⟩
    rw [Nat.cast_succ]
    linarith only [t,w i hi]

theorem sparse (p : 0 < N) (b : Blind I f) (h : Small N I f) (r : Rich N I f) :
    I.card < depthLimit N := by
  by_contra! v
  obtain ⟨i,_,t⟩ := descent p b h r v
  have q : (N : ℝ)^3 < 2*(((N^3/2+1 : ℕ) : ℝ)) := by
    exact_mod_cast (show N^3 < 2*(N^3/2+1) by omega)
  linarith only [q,t,mul_nonneg (by positivity : 0 ≤ (N : ℝ)^3) (power_bounds I f i).1]

end Window

#print axioms Window.need_bound
#print axioms Window.step
#print axioms Window.descent
#print axioms Window.sparse
end Bounds86
