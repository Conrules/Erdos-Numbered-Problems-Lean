import ErdosGraph3.TriangleWindowsJoint

/-!
# Simultaneous limits in every fixed relative window

One set carries both limits and meets [n,(1+ε)n] for every
sufficiently large n, for each ε > 0. The limits along the
whole sequence of indices remain open.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical
open Asymptotics
open scoped Filter

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

def FrequentWindows (E : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ k ∈ E, n ≤ k ∧ (k:ℝ) ≤ (1+ε)*n

theorem frequent : FrequentWindows jointSet := by
  intro ε e
  obtain ⟨w,u⟩ := exists_nat_ge (2/ε)
  filter_upwards [eventually_ge_atTop 2,depth_grows.eventually_ge_atTop 1,
    depth_grows.eventually_ge_atTop w] with n i p t
  obtain ⟨k,j,s,a⟩ := locate i p
  refine ⟨k,j,s,?_⟩
  have b : (depth n:ℝ)*((k:ℝ)-n) ≤ 2*n := by
    rw [← Nat.cast_sub s];exact_mod_cast a
  have r := (div_le_iff₀ e).mp (u.trans (show (w:ℝ) ≤ depth n by exact_mod_cast t))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < depth n by positivity)
  linarith only [b,mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) n)]

theorem FrequentWindows.unbounded {E : Set ℕ} (h : FrequentWindows E) :
    ∀ n : ℕ, ∃ k ∈ E, n ≤ k := by
  intro n
  obtain ⟨m,i,k,j,t,_⟩ := ((eventually_ge_atTop n).and
    (h 1 (by norm_num))).exists
  exact ⟨k,j,i.trans t⟩

theorem erdos_544_joint :
    ∃ S : Set ℕ, FrequentWindows S ∧
      Tendsto (fun k : ℕ => (R 3 (k+1):ℝ) - R 3 k) (atTop ⊓ 𝓟 S) atTop ∧
      (fun k : ℕ => (R 3 (k+1):ℝ) - R 3 k) =o[atTop ⊓ 𝓟 S]
        (fun k : ℕ => (k:ℝ)) :=
  ⟨jointSet,frequent,increasing_gaps,sublinear⟩

#print axioms frequent
#print axioms FrequentWindows.unbounded
#print axioms erdos_544_joint
end Bounds544
