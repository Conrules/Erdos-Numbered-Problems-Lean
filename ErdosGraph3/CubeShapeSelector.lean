import ErdosGraph3.CubeShapeLimit

/-!
# A selector bit independent of the projected word

Use one spare bit to choose a base rule. Flipping this bit and
an active bit of the same label interchanges the choices while
fixing the projected word.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

namespace Plan

variable {D : Plan m n d} {t : Fin n} {r : Rules (Fin m)}

theorem copy (D : Plan m n d) (hd : 0 < d) (a : Fin m) :
    ∃ j ∈ D.used, D.lab j = a := by
  by_contra! z
  have w := D.totals (fun i => if i = a then 1 else 0)
  have t : ∑ j ∈ D.used, (if D.lab j = a then (1:ℝ) else 0) = 0 :=
    sum_eq_zero fun i hi => if_neg (z i hi)
  rw [t] at w
  have y : (0:ℝ) < d * ∑ i : Fin m, (if i = a then (1:ℝ) else 0) := by
    rw [sum_ite_eq' _ a (fun _ => (1:ℝ)),if_pos (mem_univ _),mul_one]
    exact_mod_cast hd
  exact y.ne w

theorem other (ht : t ∈ D.spare) (hi : i ∈ D.used) : t ≠ i := by
  rintro rfl
  exact (mem_sdiff.mp ht).2 hi

theorem select_mean (hd : 0 < d) (ht : t ∈ D.spare) (F G : Finset (Fin m) → ℝ) :
    (uniform _).E (fun x => if t ∈ x then F (project D.lab x) else G (project D.lab x)) =
      ((uniform _).E F + (uniform _).E G)/2 := by
  obtain ⟨i,hi,r⟩ := D.copy hd (D.lab t)
  let H := fun x => if t ∈ x then F (project D.lab x) else G (project D.lab x)
  have a (x : Finset (Fin n)) :
      H x + H (toggle i (toggle t x)) = F (project D.lab x) + G (project D.lab x) := by
    simp only [H,toggle_other (other ht hi),mem_toggle_self,project_toggle,r,toggle_twice]
    split_ifs <;> first | contradiction | rfl | exact add_comm _ _
  have u := (uniform _).congr a
  rw [(uniform _).add,(uniform _).add,mean_toggle t (fun x => H (toggle i x)),
    mean_toggle i H,uniform_project D.onto F,uniform_project D.onto G] at u
  change (uniform _).E H = _
  linarith only [u]

def glue (D : Plan m n d) (t : Fin n) (f r : Rules (Fin m)) : Rules (Fin n) :=
  fun i x => if t ∈ x then D.embed f (allOn n) i x else D.embed r (allOn n) i x

theorem glue_other (_ht : t ∈ D.spare) (f r : Rules (Fin m)) (hi : i ∈ D.spare)
    (x : Finset (Fin n)) : D.glue t f r i x = 1 := by
  simp [glue,embed,(mem_sdiff.mp hi).2,allOn]

theorem glue_blind (ht : t ∈ D.spare) (b : Blind univ f) (c : Blind univ r) :
    Blind univ (D.glue t f r) := by
  intro i hi x
  by_cases u : i ∈ D.used
  · have w : t ∈ insert i x ↔ t ∈ x := by simp [other ht u]
    simp only [glue,w,D.embed_blind b (on_blind n) i hi,D.embed_blind c (on_blind n) i hi]
  have v : i ∈ D.spare := mem_sdiff.mpr ⟨hi,u⟩
  rw [glue_other ht _ _ v,glue_other ht _ _ v]

end Plan

end Shape

#print axioms Shape.Plan.copy
#print axioms Shape.Plan.select_mean
#print axioms Shape.Plan.glue_blind
end Bounds86
