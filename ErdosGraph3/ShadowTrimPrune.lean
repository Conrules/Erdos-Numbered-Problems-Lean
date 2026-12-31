import ErdosGraph3.ShadowTrimWitness

/-!
# A linear exceptional family for arbitrary uniformity

After discarding at most (k−1)² n edges, the sum of the
excess intersection sizes at each edge is at most
⌊(k−3)/2⌋. This does not assume linearity.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

lemma cover_bound {ι : Type} {T : Finset ι} {B : ι → Finset (Finset V)}
    (t : F ⊆ T.biUnion B) (u : ∀ i ∈ T, #(B i) ≤ b) : #F ≤ #T*b := by
  refine (card_le_card t).trans (card_biUnion_le.trans ?_)
  simpa using (sum_le_sum u)

def heavy (H : Finset (Finset V)) (κ : ℕ) := H.filter (fun e => κ/2 < load H e)

lemma mem_heavy : e ∈ links (heavy H κ) x ↔ e ∈ links H x ∧ κ/2 < load H e := by
  simp only [heavy,links,mem_filter]
  tauto

lemma heavy_local (s : Sparse H h (κ+3)) (x : V) :
    #(links (heavy H κ) x) ≤ (κ+2)^2 := by
  by_cases z : κ+3 ≤ #(links H x)
  · by_cases w : (links (heavy H κ) x).Nonempty
    · obtain ⟨e,m⟩ := w
      obtain ⟨p,u⟩ := mem_heavy.mp m
      have i := (mem_filter.mp p).1
      have y : links (heavy H κ) x ⊆ (star H e).biUnion (star H) := by
        intro f l
        obtain ⟨q,v⟩ := mem_heavy.mp l
        obtain ⟨g,j,r⟩ := stars_meet s z p u q v
        exact mem_biUnion.mpr ⟨g,j,mem_star r (mem_filter.mp q).1⟩
      rw [sq]
      refine (cover_bound y (b := κ+2) ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro g j
        have := star_size s (star_subset i j)
        omega
      · have := star_size s i
        omega
    · simp [not_nonempty_iff_eq_empty.mp w]
  · have t : links (heavy H κ) x ⊆ links H x := fun _ l => (mem_heavy.mp l).1
    refine (card_le_card t).trans (le_trans (b := κ+2) (by omega) ?_)
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by omega)

lemma prune [Fintype V] (s : Sparse H h (κ+3)) :
    ∃ E ⊆ H, #H ≤ #E + Fintype.card V * (κ+2)^2 ∧ ∀ e ∈ E, load E e ≤ κ/2 := by
  have t : heavy H κ ⊆ univ.biUnion (links (heavy H κ)) := by
    intro e m
    have y : 0 < #e := by rw [s.shape.size (mem_filter.mp m).1]; omega
    obtain ⟨x,w⟩ := card_pos.mp y
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨m,w⟩⟩
  have u := cover_bound t (fun x _ => heavy_local s x)
  rw [card_univ] at u
  refine ⟨H \ heavy H κ,sdiff_subset,?_,?_⟩
  · have y := card_sdiff_add_card_eq_card (show heavy H κ ⊆ H from filter_subset _ _)
    omega
  · intro e m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    exact (load_mono e sdiff_subset).trans (le_of_not_gt (fun a => j (mem_filter.mpr ⟨i,a⟩)))

#print axioms heavy_local
#print axioms prune
end Bounds1178.Trim
