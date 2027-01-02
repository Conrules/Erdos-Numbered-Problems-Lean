import ErdosGraph3.StarDefectBound
import ErdosGraph3.StarPlanePolar

/-!
# The four-vertex endpoint

Minimum degree two forces a four-cycle at order four.
The only possible degree-three vertex would have three
neighbours paired off by triangles.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z : V}

lemma four (s : Fintype.card V = 4) (h : Thin G) (f : ∀ x, 2 ≤ G.degree x) :
    Near G 1 1 := by
  have a (x : V) : G.degree x ≤ #(reach G x) := by
    rw [h.sum_paths,← card_neighborFinset_eq_degree G x]
    simpa only [sum_const,smul_eq_mul,mul_one] using
      sum_le_sum (s := G.neighborFinset x)
        (f := fun _ => 1) (g := fun y => G.degree y - 1)
        (fun y _ => by have := f y; omega)
  have b (x : V) : G.degree x = 2 := by
    have t := partition G x
    have := a x
    have := f x
    by_contra d
    have u : G.degree x = 3 := by omega
    have w : (gap G).degree x = 0 := by omega
    have e : Even #(G.neighborFinset x) := by
      apply paired_even (G := G)
      intro y hy
      have r := (G.mem_neighborFinset x y).mp hy
      have j : ¬ (gap G).Adj x y := by
        intro v
        have z := card_pos.mpr ⟨_,((gap G).mem_neighborFinset _ _).mpr v⟩
        rw [card_neighborFinset_eq_degree,w] at z
        omega
      rw [gap_iff] at j
      push Not at j
      obtain ⟨z,xz,yz⟩ := j r.ne
      exact ⟨z,⟨(G.mem_neighborFinset x z).mpr xz,yz⟩,fun q p =>
        h r.ne ((G.mem_neighborFinset _ _).mp p.1) p.2 xz yz⟩
    rw [card_neighborFinset_eq_degree,u] at e
    exact (by decide : ¬ Even 3) e
  refine ⟨h,s,b,fun x => ?_⟩
  have t := partition G x
  rw [h.sum_paths] at t
  simp only [b,sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at t
  omega

theorem two : ramsey 2 = 4 := by
  apply le_antisymm
  · apply ramsey_upper (d := 2) rfl
    exact fun _ h f => obstruction (four (Fintype.card_fin _) h f) (by decide)
  let G : SimpleGraph (Fin 3) := ⊤
  have i : Thin G := by
    intro x y a b e u v w t
    have := u.ne
    have := v.ne
    have := w.ne
    have := t.ne
    omega
  have l (x : Fin 3) : 1 ≤ G.degree x := by
    simp [G]
  exact ramsey_lower (n := 2) (d := 1) (Fintype.card_fin _) i l
#print axioms four
#print axioms two
end Bounds552.Defect
