import ErdosGraph3.CubeCriticalBoundary

/-!
# Parity edges on the spare directions

Retain half the edges on each spare direction by testing the
parity of all other bits. This gives no complete square on a
pair of different directions involving a spare one. Only the
diagonal needs a correction in the probability with replacement.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Scale

open Bounds86.Shape Bounds86.Dense Bounds86.Sweep

variable {m n d k : ℕ} {f : Rules (Fin m)} {D : Plan m n d} {i j : Fin n}
  {p q t : ℝ}

def fill (D : Plan m n d) (f : Rules (Fin m)) := D.embed f (striped ∅)

theorem fill_blind (b : Blind univ f) (D : Plan m n d) : Blind univ (fill D f) :=
  D.embed_blind b (striped_blind _)

theorem half_spare (hn : 2 ≤ n) (i : Fin n) :
    present (striped ∅) i = 1/2 := by
  have e (x : Finset (Fin n)) :
      sign (striped ∅ i x) = 2 * edge (striped ∅) i x - 1 := by
    by_cases z : striped ∅ i x = 1 <;> norm_num [sign,edge,ind,z]
  have u := striped_bias hn ∅ i
  rw [bias,if_neg (notMem_empty _)] at u
  have v := (uniform _).congr e
  rw [(uniform _).sub,(uniform _).left,(uniform _).const] at v
  unfold present
  linarith only [u,v]

theorem fill_mass (hn : 2 ≤ n) (D : Plan m n d) (f : Rules (Fin m)) :
    mass (fill D f) = d * mass f + D.spare.card/2 := by
  rw [fill,D.mass_embed]
  simp only [half_spare hn,sum_const,nsmul_eq_mul]
  ring

theorem unused (hi : i ∈ D.spare) (f : Rules (Fin m)) :
    present (fill D f) i = present (striped ∅) i := D.embed_other _ _ hi

theorem no_pair (hi : i ∈ D.spare) (e : j ≠ i) (f : Rules (Fin m)) :
    whole (fill D f) i j = 0 := by
  have w (x : Finset (Fin n)) : ¬ both (fill D f) i j x := by
    intro h
    obtain ⟨a,b⟩ := (twin_iff _ _ _ _).mp h.1
    simp only [fill,Plan.embed,if_neg (mem_sdiff.mp hi).2] at a b
    have t := striped_flip (A := ∅) (notMem_empty i) e x
    rw [a,b] at t
    norm_num [sign] at t
  simp [whole,prob,ind,w,(uniform _).const]

theorem spare_row (hn : 2 ≤ n) (b : Blind univ f) (hi : i ∈ D.spare) :
    ∑ j, whole (fill D f) i j = 1/2 := by
  rw [sum_eq_single_of_mem i (mem_univ _) (fun _ _ h => no_pair hi h _),
    whole_self (fill_blind b D),unused hi,half_spare hn]

theorem fill_area (hn : 2 ≤ n) (b : Blind univ f) (D : Plan m n d) :
    area (fill D f) = (d:ℝ)^2 * area f + D.spare.card/2 := by
  have e (i : Fin n) (hi : i ∈ D.used) :
      ∑ j, whole (fill D f) i j = ∑ j ∈ D.used, whole (fill D f) i j := by
    rw [D.split_sum,sum_eq_zero (s := D.spare),add_zero]
    intro j hj
    rw [whole_swap,no_pair hj (Plan.other hj hi).symm]
  rw [area,pairs,D.split_sum,sum_congr rfl e,sum_congr rfl (fun _ h => spare_row hn b h)]
  rw [← D.area_used f (striped ∅),sum_const,nsmul_eq_mul]
  unfold fill pairs
  ring

end Scale

#print axioms Scale.fill_mass
#print axioms Scale.no_pair
#print axioms Scale.fill_area
end Bounds86
