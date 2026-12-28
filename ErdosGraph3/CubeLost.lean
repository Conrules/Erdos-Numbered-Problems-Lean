import ErdosGraph3.CubeEditPair

/-!
# Only removed edges can destroy reference squares

Trim the reference to edges at lower endpoints and intersect it
with the actual graph. Its disagreement then counts each deleted
edge in one orientation. This also gives the exact cost of
deletions in transferring a bias estimate.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {f g : Rules V}

def crop (f g : Rules V) : Rules V :=
  fun i x => if i ∉ x ∧ g i x = 1 ∧ f i x = 1 then 1 else 0

@[simp] theorem crop_iff (f g : Rules V) (i : V) (x : Finset V) :
    crop f g i x = 1 ↔ i ∉ x ∧ g i x = 1 ∧ f i x = 1 := by
  simp [crop]

theorem crop_free (q : SquareFree I f) (g : Rules V) : SquareFree I (crop f g) :=
  fun i hi j hj lt x ni nj u v w z => q i hi j hj lt x ni nj
    ((crop_iff _ _ _ _).mp u).2.2 ((crop_iff _ _ _ _).mp v).2.2
    ((crop_iff _ _ _ _).mp w).2.2 ((crop_iff _ _ _ _).mp z).2.2

theorem crop_full (g : Rules V) (i j : V) (x : Finset V) :
    full (crop g g) i j x ↔ full g i j x := by
  constructor
  · rintro ⟨lt,ni,nj,u,v,w,z⟩
    exact ⟨lt,ni,nj,((crop_iff _ _ _ _).mp u).2.2,((crop_iff _ _ _ _).mp v).2.2,
      ((crop_iff _ _ _ _).mp w).2.2,((crop_iff _ _ _ _).mp z).2.2⟩
  · rintro ⟨lt,ni,nj,u,v,w,z⟩
    simp only [full,crop_iff,mem_insert,lt.ne,lt.ne',ni,nj,u,v,w,z,lt]
    simp

def removed (f g : Rules V) (i : V) (x : Finset V) :=
  ind (g i x = 1 ∧ f i x ≠ 1)

theorem crop_diff (f g : Rules V) (i : V) (x : Finset V) :
    ind (crop f g i x ≠ crop g g i x) = if i ∈ x then 0 else removed f g i x := by
  by_cases e : i ∈ x
  · simp [crop,e,ind]
  · by_cases h : g i x = 1 <;> by_cases t : f i x = 1 <;> simp [removed,crop,ind,e,h,t]

variable [Fintype V]

omit [LinearOrder V] in
def del (f g : Rules V) (i : V) := (uniform V).E (removed f g i)

omit [LinearOrder V] in
theorem del_le (f g : Rules V) (i : V) : del f g i ≤ err f g i := by
  apply (uniform V).mono
  intro x
  by_cases h : g i x = 1 ∧ f i x ≠ 1
  · simp [removed,ind,h]
  · rw [removed,ind,if_neg h]
    exact ind_nn _

omit [LinearOrder V] in
theorem del_transfer (f g : Rules V) (i : V) :
    bias f i + 4 * del f g i = bias g i + 2 * err f g i := by
  have e (x : Finset V) :
      sign (f i x) + 4 * removed f g i x = sign (g i x) + 2 * ind (f i x ≠ g i x) := by
    by_cases h : f i x = g i x
    · simp [h,removed,ind]
    · have t : ¬ (f i x = 1 ∧ g i x = 1) := fun a => h (a.1.trans a.2.symm)
      have u : ∀ x y : ZMod 2, x ≠ y → x = 1 ∨ y = 1 := by decide
      rcases u _ _ h with a|a
      · have b : g i x ≠ 1 := fun c => t ⟨a,c⟩
        norm_num [sign,removed,ind,b,a,Ne.symm b]
      · have b : f i x ≠ 1 := fun c => t ⟨c,a⟩
        norm_num [sign,removed,ind,h,b,a]
  have u := (uniform V).congr e
  rw [(uniform V).add,(uniform V).add,(uniform V).left,(uniform V).left] at u
  exact u

theorem err_crop (b : Blind I f) (c : Blind I g) {i : V} (hi : i ∈ I) :
    2 * err (crop f g) (crop g g) i = del f g i := by
  let v (x : Finset V) := ind (crop f g i x ≠ crop g g i x)
  have e (x : Finset V) : v x + v (toggle i x) = removed f g i x := by
    by_cases h : i ∈ x
    · have r := b i hi (x.erase i)
      have t := c i hi (x.erase i)
      rw [insert_erase h] at r t
      simp [v,crop_diff,toggle,h,removed,r,t]
    · simp [v,crop_diff,toggle,h]
  have y := (uniform V).congr e
  rw [(uniform V).add,mean_toggle,← two_mul] at y
  exact y

theorem square_del (q : SquareFree I f) (b : Blind I f) (c : Blind I g)
    {i j : V} (hi : i ∈ I) (hj : j ∈ I) :
    2 * sqRate g i j ≤ del f g i + del f g j := by
  have u := square_loss (crop_free q g) (crop g g) hi hj
  have v : sqRate (crop g g) i j = sqRate g i j := by simp [sqRate,crop_full]
  rw [v] at u
  rw [← err_crop b c hi,← err_crop b c hj,← mul_add]
  exact mul_le_mul_of_nonneg_left u (by norm_num)

#print axioms del_transfer
#print axioms square_del
end Bounds86
