import ErdosGraph3.ShadowAngleRatio

/-!
# Amortized triangle bound for linear hypergraphs

Keep removing nonempty closed groups until each edge
has at most k−2 remaining angles. The total number of
ordered Berge triangles is at most 3(k−3)/(k−1) times
the number of angles, plus an explicit term linear in
the number of edges.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def remainder (κ : ℕ) := ((κ:ℝ)-ratio κ)*(κ+1)

lemma remainder_nn (κ : ℕ) : 0 ≤ remainder κ :=
  mul_nonneg (sub_nonneg.mpr (ratio_le κ)) (by positivity)

lemma small_tally (a : Sparse H h (κ+3)) (v : Valid H A)
    (t : ∀ e ∈ H, #(prior A e H) ≤ κ+1) :
    tally H A ≤ ratio κ * Energy.mass A + remainder κ * Energy.mass H := by
  have y : Energy.mass A ≤ Energy.mass H * (κ+1) := by
    rw [row_count v]
    refine (sum_le_sum (g := fun _ => (κ:ℝ)+1) ?_).trans (by simp [Energy.mass,mul_add])
    intro e m
    exact_mod_cast t e m
  have q : tally H A ≤ Energy.mass A * κ := by
    refine (sum_le_sum (g := fun _ => (κ:ℝ)) ?_).trans (by simp [Energy.mass])
    rintro ⟨e,f⟩ m
    exact_mod_cast completions_limit a v m
  unfold remainder
  linarith only [q,mul_le_mul_of_nonneg_left y (sub_nonneg.mpr (ratio_le κ))]

lemma large_row (a : Sparse H h (κ+3)) (l : Linear H h) (v : Valid H A)
    (p : e ∈ H) (t : κ+1 < #(prior A e H)) :
    ∃ S, S ⊆ H ∧ (inside A S).Nonempty ∧ #S < κ+3 ∧ Closed H A S ∧ Credit A S := by
  obtain ⟨B,b⟩ := core_exists a (by omega) p
  have i : ¬ prior A e H ⊆ B := by
    intro j
    have m := card_le_card (show insert e (prior A e H) ⊆ B from insert_subset b.hit j)
    have d : e ∉ prior A e H := fun w => (v.legal (mem_prior.mp w).2).2.2.1 rfl
    rw [card_insert_of_notMem d] at m
    have := b.few
    omega
  obtain ⟨f,q,w⟩ := not_subset.mp i
  obtain ⟨S,y,u,r,c,z⟩ := find_closed a l v b (mem_prior.mp q).2 w
  exact ⟨S,y,⟨_,u⟩,r,c,z⟩

theorem amortized (a : Sparse H h (κ+3)) (l : Linear H h) (v : Valid H A) :
    tally H A ≤ ratio κ * Energy.mass A + remainder κ * Energy.mass H := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases u : ∀ e ∈ H, #(prior A e H) ≤ κ+1
    · exact small_tally a v u
    push Not at u
    obtain ⟨e,p,t⟩ := u
    obtain ⟨S,s,w,i,c,r⟩ := large_row a l v p t
    have b : S.Nonempty := by
      obtain ⟨⟨f,g⟩,m⟩ := w
      exact ⟨f,(mem_inside.mp m).2.1⟩
    have d : A \ inside A S ⊂ A := by
      refine ⟨sdiff_subset,fun q => ?_⟩
      obtain ⟨x,m⟩ := w
      exact (mem_sdiff.mp (q (sub_angles _ _ m))).2 m
    have y := ih _ d (c.remove v)
    have z : Energy.mass (A \ inside A S) + Energy.mass (inside A S) = Energy.mass A := by
      exact_mod_cast card_sdiff_add_card_eq_card (sub_angles A S)
    linarith only [tally_split c s,ratio_bound v b i r,y,
      congrArg (fun x => ratio κ * x) z]

#print axioms small_tally
#print axioms large_row
#print axioms amortized
end Bounds1178.Angles
