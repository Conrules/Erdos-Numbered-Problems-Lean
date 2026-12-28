import ErdosGraph3.CubeSpectrum

/-!
# Positive projection for a family of parity queries

Complete a list of parity queries by including the empty mask
and closing under symmetric difference. The projection kernel
equals the number of masks on pairs with identical answers and
zero on all other pairs.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {L T : Finset (Finset V)} {x y : Finset V}

/-- A finite subgroup under symmetric difference. -/
structure ClosedMasks (L : Finset (Finset V)) : Prop where
  unit : ∅ ∈ L
  mul : ∀ S ∈ L, ∀ T ∈ L, flips S T ∈ L

def Agree (L : Finset (Finset V)) (x y : Finset V) :=
  ∀ S ∈ L, walsh S x = walsh S y

def kernel (L : Finset (Finset V)) (x y : Finset V) :=
  ∑ S ∈ L, walsh S x * walsh S y

theorem kernel_symm (L : Finset (Finset V)) (x y : Finset V) :
    kernel L x y = kernel L y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem ClosedMasks.shift (h : ClosedMasks L) {S : Finset V} (u : S ∈ L) (x y : Finset V) :
    (walsh S x * walsh S y) * kernel L x y = kernel L x y := by
  rw [kernel,mul_sum]
  refine sum_bij (fun T _ => flips S T) (h.mul S u) ?_ ?_ ?_
  · exact fun _ _ _ _ e => (flips_twice S).injective e
  · intro T t
    exact ⟨_,h.mul S u T t,flips_twice S T⟩
  · intro T _
    rw [mul_mul_mul_comm,walsh_mul,walsh_mul]

theorem ClosedMasks.kernel_eq (h : ClosedMasks L) (x y : Finset V) :
    kernel L x y = if Agree L x y then (L.card : ℝ) else 0 := by
  by_cases e : Agree L x y
  · have t (S : Finset V) (u : S ∈ L) : walsh S x * walsh S y = 1 := by
      rw [e S u,walsh_sq]
    rw [if_pos e,kernel,sum_congr rfl t,sum_const,nsmul_eq_mul,mul_one]
  · rw [if_neg e]
    unfold Agree at e
    push Not at e
    obtain ⟨S,u,t⟩ := e
    have v := h.shift u x y
    by_contra n
    have w : walsh S x * walsh S y = 1 :=
      mul_right_cancel₀ n (v.trans (one_mul _).symm)
    apply t
    calc
      _ = walsh S x * (walsh S y * walsh S y) := by rw [walsh_sq,mul_one]
      _ = _ := by rw [← mul_assoc,w,one_mul]

theorem ClosedMasks.nn (h : ClosedMasks L) (x y : Finset V) : 0 ≤ kernel L x y := by
  rw [h.kernel_eq]
  split <;> simp

variable [Fintype V]

theorem projection (L : Finset (Finset V)) (u : Finset V → ℝ) (x : Finset V) :
    proj L u x = (uniform V).E (fun y => u y * kernel L x y) := by
  simp only [kernel,mul_sum]
  rw [mean_sum L (fun S y => u y * (walsh S x * walsh S y))]
  apply sum_congr rfl
  intro S _
  rw [coeff,← (uniform V).right]
  apply (uniform V).congr
  intro y
  ring

theorem ClosedMasks.avg (h : ClosedMasks L) (x : Finset V) :
    (uniform V).E (kernel L x) = 1 := by
  unfold kernel
  rw [mean_sum L (fun S y => walsh S x * walsh S y)]
  simp only [(uniform V).left,walsh_mean]
  simp [h.unit]

theorem ClosedMasks.fixed (h : ClosedMasks L) {u : Finset V → ℝ}
    (a : ∀ x y, Agree L x y → u x = u y) : proj L u = u := by
  funext x
  rw [projection]
  have b : (uniform V).E (fun y => u x * kernel L x y) = u x := by
    rw [(uniform V).left,h.avg,mul_one]
  refine Eq.trans ((uniform V).congr ?_) b
  intro y
  by_cases e : Agree L x y
  · rw [a x y e]
  · rw [h.kernel_eq,if_neg e,mul_zero,mul_zero]

theorem ClosedMasks.inner (h : ClosedMasks L) {u : Finset V → ℝ}
    (a : ∀ x y, Agree L x y → u x = u y) (v : Finset V → ℝ) :
    (uniform V).E (fun x => u x * proj L v x) = (uniform V).E (fun x => u x * v x) := by
  have b := proj_inner L u v
  rw [h.fixed a] at b
  rw [proj_inner,← sum_congr rfl (show ∀ S ∈ L, coeff u S * coeff v S =
    coeff v S * coeff u S from fun _ _ => mul_comm _ _),← b]
  exact (uniform V).congr fun _ => mul_comm _ _

theorem ClosedMasks.total (h : ClosedMasks L) (u : Finset V → ℝ) :
    (uniform V).E (proj L u) = (uniform V).E u := by
  simpa only [one_mul] using h.inner (u := fun _ => 1) (fun _ _ _ => rfl) u

theorem ClosedMasks.mono (h : ClosedMasks L) {u v : Finset V → ℝ} (e : ∀ x, u x ≤ v x)
    (x : Finset V) : proj L u x ≤ proj L v x := by
  rw [projection,projection]
  exact (uniform V).mono fun y => mul_le_mul_of_nonneg_right (e y) (h.nn x y)

#print axioms ClosedMasks.kernel_eq
#print axioms ClosedMasks.inner
#print axioms ClosedMasks.mono
end Bounds86
