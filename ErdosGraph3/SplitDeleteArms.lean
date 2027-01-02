import ErdosGraph3.SplitDeleteLeaves

/-!
# The only surviving factors at a marked triple

For two leaves and one other coordinate there is no internal triple
factor. If the two marked pairs are present, these are precisely the
host edges on the marked scope.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable {U V R T : Finset (Finset I)} {G W : Finset I → (I → X) → ℝ}

variable [Fintype I] [Fintype X] {S : I → Law X}

variable {O Z : Finset I}

variable {i j o : I} {Y : X → X → X → ℝ} {J : X → X → ℝ}

omit [Fintype I] [Fintype X] in
theorem scope_size (u : i ∈ Z) (v : j ∈ Z) (d : i ≠ j) (s : {o,i,j} ⊆ e) :
    2 ≤ (Z ∩ e).card := by
  have h : ({i,j} : Finset I) ⊆ Z ∩ e := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
    exact ⟨⟨u,s (by simp)⟩,v,s (by simp)⟩
  simpa [d] using card_le_card h

omit [Fintype I] [Fintype X] in
theorem forbid (t : Simple T 3 W D) (z : Leaves Z U T)
    (u : i ∈ Z) (v : j ∈ Z) (d : i ≠ j) (o : I) (e : Finset I) (m : e ∈ T) :
    ¬ e ⊆ {o,i,j} := by
  intro s
  have h : ({o,i,j} : Finset I).card ≤ 3 := by
    have h := card_insert_le o ({i,j} : Finset I)
    simpa [d] using h
  have b := eq_of_subset_of_card_le s (h.trans (t e m).1.ge)
  exact (show ¬ (2:ℕ) ≤ 1 by decide)
    ((scope_size u v d b.symm.subset).trans (z.2 e m))

omit [Fintype I] [Fintype X] in
theorem both_arms (t : Simple U 2 G L) (z : Leaves Z U T)
    (u : i ∈ Z) (v : j ∈ Z) (a : {o,i} ∈ U) (b : {o,j} ∈ U) :
    host U {o,i,j} = {{o,i},{o,j}} := by
  ext e
  simp only [host,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨m,s⟩
    have e₀ : o ∈ e := by
      by_contra w
      have h : Z ∩ e = e := inter_eq_right.mpr (by
        intro l hl
        have d : l ≠ o := fun q => w (q ▸ hl)
        rcases (mem_insert.mp (s hl)).resolve_left d |> mem_insert.mp with rfl|y
        · exact u
        · exact mem_singleton.mp y ▸ v)
      have r := z.1 e m
      rw [h,(t e m).1] at r
      omega
    obtain ⟨l,h⟩ := card_eq_one.mp (show (e.erase o).card = 1 by
      rw [card_erase_of_mem e₀,(t e m).1])
    have w := mem_erase.mp (show l ∈ e.erase o by rw [h]; simp)
    have p := (mem_insert.mp (s w.2)).resolve_left w.1
    rw [← insert_erase e₀,h]
    rcases mem_insert.mp p with rfl|p
    · exact Or.inl rfl
    · rw [mem_singleton.mp p]
      exact Or.inr rfl
  · rintro (rfl|rfl) <;> simp [a,b]

#print axioms forbid
#print axioms both_arms
end Bounds562.Star.Delete
