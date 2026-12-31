import ErdosGraph3.SkewProfileStretch

/-!
# Allowing equality in the density constraint

A small downward change to the first tolerance preserves the
strict rate condition. For two phases the weights are 3 and 1.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

open scoped Topology

theorem closed (a : proper L) (h : weighted L ≤ α*(L.length:ℝ)^2)
    (b : 0 < c) (f : c*(2*cost L) < L.length) : below α c := by
  cases L with
  | nil => simp [cost] at f
  | cons p L =>
    obtain ⟨⟨j,q⟩,u⟩ := proper_cons.mp a
    let F := fun x => c * (2 * (rate x + cost L))
    have v : Continuous F := by unfold F rate;fun_prop
    have i : ∀ᶠ x in 𝓝[<] p, F x < ((p::L).length:ℝ) :=
      (v.continuousAt.tendsto.eventually
        (gt_mem_nhds (show F p < ((p::L).length:ℝ) from f))).filter_mono nhdsWithin_le_nhds
    have g : ∀ᶠ x in 𝓝[<] p, 0 < x :=
      (show ∀ᶠ x in 𝓝 p, 0 < x from lt_mem_nhds j).filter_mono nhdsWithin_le_nhds
    obtain ⟨x,⟨l,r⟩,k⟩ := ((i.and g).and eventually_mem_nhdsWithin).exists
    change x < p at k
    refine weighted_profile (L := x::L) (proper_cons.mpr ⟨⟨r,k.le.trans q⟩,u⟩) ?_ b l
    rw [weighted,List.length_cons] at h ⊢
    exact lt_of_lt_of_le (add_lt_add_left
      (mul_lt_mul_of_pos_left k (by positivity : 0 < 2*(L.length:ℝ)+1)) _) h

theorem two (l : 0 < p) (r : p ≤ 1/2) (u : 0 < q) (v : q ≤ 1/2)
    (j : 3*p + q ≤ 4*α) (b : 0 < c) (f : c*(rate p+rate q) < 1) : below α c := by
  refine closed (L := [p,q]) ?_ ?_ b ?_
  · exact proper_cons.mpr ⟨⟨l,r⟩,proper_cons.mpr ⟨⟨u,v⟩,by simp [proper]⟩⟩
  · norm_num [weighted]
    linarith only [j]
  norm_num [cost]
  linarith only [f]
#print axioms closed
#print axioms two
end Bounds563.Profile
