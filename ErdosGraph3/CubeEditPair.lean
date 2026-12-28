import ErdosGraph3.CubePressurePair

/-!
# The square loss at two directions

For a fixed pair of directions, an edge belongs to only one
square using them. The estimate below counts disagreements on
the two halves separately, without repeating the loss.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {f g : Rules V}

def loss (f g : Rules V) (i j : V) (x : Finset V) :=
  if j ∈ x then 0 else ind (f i x ≠ g i x) + ind (f i (insert j x) ≠ g i (insert j x))

theorem loss_nn (f g : Rules V) (i j : V) (x : Finset V) : 0 ≤ loss f g i j x := by
  unfold loss
  split
  · exact le_rfl
  · exact add_nonneg (ind_nn _) (ind_nn _)

theorem loss_point (q : SquareFree I f) (g : Rules V) {i j : V} (hi : i ∈ I)
    (hj : j ∈ I) (x : Finset V) :
    ind (full g i j x) ≤ loss f g i j x + loss f g j i x := by
  by_cases e : full g i j x
  · rw [ind,if_pos e]
    obtain ⟨lt,ni,nj,a,b,c,d⟩ := e
    rw [loss,if_neg nj,loss,if_neg ni]
    have h : ¬ (f i x = g i x ∧ f i (insert j x) = g i (insert j x) ∧
        f j x = g j x ∧ f j (insert i x) = g j (insert i x)) := by
      rintro ⟨u,v,w,z⟩
      exact q i hi j hj lt x ni nj (u.trans a) (v.trans b) (w.trans c) (z.trans d)
    unfold ind
    split_ifs <;> norm_num
    all_goals exfalso; exact h (by tauto)
  · rw [ind,if_neg e]
    exact add_nonneg (loss_nn _ _ _ _ _) (loss_nn _ _ _ _ _)

variable [Fintype V]

omit [LinearOrder V] in
theorem err_nn (f g : Rules V) (i : V) : 0 ≤ err f g i :=
  (uniform V).nnE fun _ => ind_nn _

omit [LinearOrder V] in
theorem bias_err (f g : Rules V) (i : V) : bias f i ≤ bias g i + 2 * err f g i := by
  have e (x : Finset V) : sign (f i x) ≤ sign (g i x) + 2 * ind (f i x ≠ g i x) := by
    by_cases h : f i x = g i x
    · simp [h,ind]
    · rw [ind,if_pos h]
      unfold sign
      split_ifs <;> norm_num
  exact ((uniform V).mono e).trans_eq (by rw [(uniform V).add,(uniform V).left]; rfl)

theorem mean_loss (f g : Rules V) (i j : V) :
    (uniform V).E (loss f g i j) = err f g i := by
  let d (x : Finset V) := ind (f i x ≠ g i x)
  have t (x : Finset V) :
      loss f g i j x + loss f g i j (toggle j x) = d x + d (toggle j x) := by
    by_cases u : j ∈ x
    · simp [loss,toggle,u,d,insert_erase u,add_comm]
    · simp [loss,toggle,u,d]
  have v := (uniform V).congr t
  rw [(uniform V).add,mean_toggle,(uniform V).add,mean_toggle] at v
  change _ = (uniform V).E d
  linarith

theorem square_loss (q : SquareFree I f) (g : Rules V) {i j : V}
    (hi : i ∈ I) (hj : j ∈ I) :
    sqRate g i j ≤ err f g i + err f g j := by
  have u := (uniform V).mono (loss_point q g hi hj)
  rw [(uniform V).add,mean_loss,mean_loss] at u
  exact u

theorem pressure_loss (q : SquareFree I f) (h : SideSymmetric I g)
    {A B : Block I} (s : A.Before B ∨ B.Before A) {N : ℕ} (hp : 0 < N)
    (al : A.lo.card = N^2) (ar : A.hi.card = N^2)
    (bl : B.lo.card = N^2) (br : B.hi.card = N^2) :
    (uniform V).E (fun x => A.pressure g N x * B.pressure g N x) ≤
      err f g A.p + err f g B.p := by
  rcases s with t|t
  · exact (Block.pressure_pair h t hp ar bl).trans (square_loss q _ A.pin B.pin)
  · simp only [mul_comm (A.pressure _ _ _),add_comm (err _ _ A.p)]
    exact (Block.pressure_pair h t hp br al).trans (square_loss q _ B.pin A.pin)

#print axioms bias_err
#print axioms square_loss
#print axioms pressure_loss
end Bounds86
